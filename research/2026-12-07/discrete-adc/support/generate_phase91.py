#!/usr/bin/env python3
"""Woomou exact finite-model Lean data generator."""

import json
import sys
from fractions import Fraction as F

N = 16
HALF = F(1, 2)


def rat(q):
    q = F(q)
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"({q.numerator} / {q.denominator} : ℚ)"


def lean_row(row):
    # Explicit Fin constructors: out-of-range input cannot silently wrap.
    entries = ", ".join(f"⟨{k}, by decide⟩" for k in row)
    return "![" + entries + "]"


def main():
    if len(sys.argv) != 2:
        raise SystemExit(
            "usage: python3 generate_phase91.py cells91.json "
            "> WoomouPhase91.lean"
        )

    with open(sys.argv[1], encoding="utf-8") as stream:
        data = json.load(stream)

    assert isinstance(data, list) and len(data) == 91

    parsed = []
    for obj in data:
        assert set(obj) == {"L", "U", "row"}
        L, U = F(obj["L"]), F(obj["U"])
        row = obj["row"]

        assert isinstance(row, list) and len(row) == N + 1
        assert all(type(k) is int and 0 <= k <= N for k in row)
        assert F(0) <= L < U <= F(4)

        for i, k in enumerate(row):
            a = F(i * (N - i), N)
            assert F(k) - HALF <= a * L
            assert a * U <= F(k) + HALF
            if a == 0:
                assert a * U < F(k) + HALF

        parsed.append((L, U, row))

    assert parsed[0][0] == 0
    assert parsed[-1][1] == 4
    for left, right in zip(parsed, parsed[1:]):
        assert left[1] == right[0]
        assert left[2] != right[2]

    # This is also rechecked by Lean's RowsSeparated certificate.
    assert len({tuple(row) for _, _, row in parsed}) == 91

    endpoint = []
    for i in range(N + 1):
        z = F(4 * i * (N - i), N)
        t = z + HALF
        endpoint.append(t.numerator // t.denominator)
    assert all(0 <= k <= N for k in endpoint)

    out = []
    emit = out.append

    emit("import WoomouPhase")
    emit("")
    emit("/-! Woomou: generated exact N = 16 phase data. -/")
    emit("")
    emit("namespace WoomouBifADC.Data91")
    emit("")
    emit("set_option maxRecDepth 100000")
    emit("set_option maxHeartbeats 20000000")
    emit("")

    names = []
    certs = []

    for j, (L, U, row) in enumerate(parsed):
        name = f"cell{j:03d}"
        cert = name + "_cert"
        names.append(name)
        certs.append(cert)

        emit(f"def {name} : PhaseCell 16 where")
        emit(f"  L := {rat(L)}")
        emit(f"  U := {rat(U)}")
        emit(f"  row := {lean_row(row)}")
        emit("")
        emit(f"theorem {cert} : {name}.Certified := by")
        emit("  decide +kernel")
        emit("")

    emit("def cells : List (PhaseCell 16) :=")
    emit("  [" + ", ".join(names) + "]")
    emit("")
    emit("theorem cells_length : cells.length = 91 := by")
    emit("  decide +kernel")
    emit("")
    emit("theorem cells_certificate : DiagramCertified cells := by")
    emit("  refine ⟨?_, ?_⟩")
    emit("  · decide +kernel")
    emit("  · exact ⟨" + ", ".join(certs + ["True.intro"]) + "⟩")
    emit("")
    emit("theorem rows_separated : RowsSeparated cells := by")
    emit("  decide +kernel")
    emit("")

    emit("""theorem phase16_partition
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    ∃! c : PhaseCell 16, c ∈ cells ∧ c.L ≤ r ∧ r < c.U :=
  phase_partition cells_certificate hr0 hr4

theorem phase16_rows
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4)
    (row : Fin 17 → Fin 17) :
    gridStep 16 r = row ↔
      ∃ c ∈ cells, c.L ≤ r ∧ r < c.U ∧ c.row = row :=
  phase_classification_iff cells_certificate hr0 hr4 row

theorem phase16_cell_fiber
    {c : PhaseCell 16} (hc : c ∈ cells)
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r < 4) :
    gridStep 16 r = c.row ↔ c.L ≤ r ∧ r < c.U :=
  phase_cell_fiber cells_certificate rows_separated hc hr0 hr4
""")

    emit("def endpointRow : Fin 17 → Fin 17 :=")
    emit("  " + lean_row(endpoint))
    emit("")
    emit("""theorem endpoint_certificate :
    PointCertified 16 (4 : ℚ) endpointRow := by
  decide +kernel

theorem endpoint_exact :
    gridStep 16 (4 : ℚ) = endpointRow :=
  pointCertified_sound endpoint_certificate

theorem phase16_closed
    {r : ℚ} (hr0 : 0 ≤ r) (hr4 : r ≤ 4) :
    (r = 4 ∧ gridStep 16 r = endpointRow) ∨
      (∃ c ∈ cells,
        c.L ≤ r ∧ r < c.U ∧ gridStep 16 r = c.row) := by
  rcases lt_or_eq_of_le hr4 with hlt | he
  · exact Or.inr (phase_classification cells_certificate hr0 hlt)
  · apply Or.inl
    refine ⟨he, ?_⟩
    simpa only [he] using endpoint_exact

end WoomouBifADC.Data91

#print axioms WoomouBifADC.Data91.cells_length
#print axioms WoomouBifADC.Data91.cells_certificate
#print axioms WoomouBifADC.Data91.rows_separated
#print axioms WoomouBifADC.Data91.phase16_partition
#print axioms WoomouBifADC.Data91.phase16_rows
#print axioms WoomouBifADC.Data91.phase16_cell_fiber
#print axioms WoomouBifADC.Data91.endpoint_exact
#print axioms WoomouBifADC.Data91.phase16_closed
""")

    sys.stdout.write("\n".join(out) + "\n")


if __name__ == "__main__":
    main()
