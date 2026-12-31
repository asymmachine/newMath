# Three 2-to-1 cellular automata are locally eventually onto

**Status (31 December 2026).** Computer-assisted proof. The argument, the programs and the independent recheck were all produced by Claude, an AI model. No human expert has reviewed it, and it has not been formalised in a proof assistant. Issue: [#32](https://github.com/asymmachine/newMath/issues/32).

## Result

Haugland, Larsen, Omland and Rustad ([arXiv 2610.33131v2](https://arxiv.org/abs/2610.33131), 19 November 2026) list, up to elementary equivalence, all open binary cellular automata of diameter at most 5 that are not bipermutive. Exactly three of them are 2-to-1. The authors mark these "?" and state that they do not know whether they are locally eventually onto (LEO), meaning that every nonempty open set is mapped onto the whole space after finitely many steps. Over F₂ the rules are:

- A = x₂ + x₃ + (x₁+x₂)(x₃x₄ + (x₃+x₄+1)x₅)
- B = x₂ + x₃ + x₁(x₃+1)x₄ + x₂(x₄+1)x₅
- C = x₂ + (x₁+x₂)(x₃x₄ + x₃x₅ + x₃ + x₄x₅) + x₃(x₄+x₅) + x₄x₅

**Theorem.** All three are LEO.

## 1. Factorisation

Let D(x)ᵢ = xᵢ + xᵢ₊₁. For P in {101, 010}, let b_P flip cell i exactly when (xᵢ₋₁, xᵢ₊₁, xᵢ₊₂) = P.

**b_P is an involution.** Take P = 101. If cell i flips, then xᵢ₋₁ = 1, xᵢ₊₁ = 0 and xᵢ₊₂ = 1. For cells i−2, i−1, i+1 and i+2 to flip one would need xᵢ₋₁ = 0, xᵢ₊₁ = 1, xᵢ₊₂ = 0 and xᵢ₊₁ = 1 respectively, so none of them flips. Hence the three cells that make cell i flip keep their values. The only conditions that involve xᵢ are those of cells i−2, i−1 and i+1, and each of them still fails because of one of these three unchanged cells, whatever xᵢ is. Flipping therefore changes no flip condition. The case P = 010 follows by complementing.

Checking the 32 inputs gives, up to a shift, A = b₁₀₁ ∘ D, B = D ∘ b₁₀₁ and C = b₀₁₀ ∘ D. Now b ∘ D = b ∘ (D ∘ b) ∘ b⁻¹, and LEO is invariant under conjugacy and under composition with shifts. It is therefore enough to show that F_P = D ∘ b_P is LEO for both P.

## 2. One step on a cylinder

Write Cyl w for the cylinder of a word w of length ℓ. Suppose b_P(Cyl u) ⊂ Cyl w. Since b_P is an involution, Cyl u ⊂ b_P(Cyl w), so F_P(Cyl w) contains D(Cyl u) = Cyl(Du), a cylinder of length |u| − 1.

Inside, u must agree with b_P(w). The word w leaves b_P(w) undetermined at most in the leftmost cell and the two rightmost cells. We choose those cells, and we extend u by e_L cells on the left and e_R cells on the right. The length changes by e_L + (e_R − 1).

## 3. Long cylinders get shorter

Treat each end as a finite game whose state is the outermost K cells of w. We choose the undetermined end cells and the extension. An adversary supplies the interior cells that we cannot see.

**The adversary is constrained.** Every cell of b_P(w) that the K visible cells determine takes its determined value. Only the inner cells whose value depends on cells outside the window (the innermost two in the left game, the innermost one in the right game) are dropped from the window and handed to the adversary, who may choose only values consistent with w. The actual word always satisfies this, so it is one possible adversary and the value of the game is an upper bound. The constraint matters: if the adversary could rewrite the innermost cells freely, the bound below would never become negative.

Let L(T) and R(T) be the worst total contributions of the two ends after T steps. For ℓ ≥ K the choices at the two ends do not interact. If L(T) + R(T) < 0, then either the length drops below K ≤ ℓ on the way, or it is below ℓ after T steps. In both cases some iterate of Cyl w contains a shorter cylinder. The computation gives:

| P | Rules | K | Largest extension per end | First T with L(T) + R(T) < 0 |
|---|---|---|---|---|
| 101 | A, B | 9 | 2 | 28 |
| 010 | C | 10 | 3 | 76 |

## 4. Short cylinders

Every word of length 1 to K − 1 is checked. Either some iterate of its cylinder contains a shorter cylinder, or some iterate is the whole space.

The second case uses exact images. F_P(x) = y holds exactly when x = b_P(z) and D(z) = y. Fixing one cell of z, the rest of z follows from y by partial sums, so the two choices of that cell give the two preimages of y. Hence y lies in the image of a set S exactly when one of these two preimages lies in S.

By induction on length, starting from the empty word, every cylinder is mapped onto the whole space after finitely many steps. ∎

## Verification

Needs Python 3 with NumPy, and a C++ compiler for the second implementation.

```bash
python3 verify.py                 # under a minute; expected output in verify.txt
cd independent
python3 decomp.py                 # factorisation and involution on cyclic words
g++ -O2 -o game game.cpp
./game 1 0 1 9 2 28               # L + R < 0 first at T = 28
./game 0 1 0 10 3 60              # L + R < 0 first at T = 60
python3 short.py 101 9            # words of length 1 to 8 (slow)
python3 short.py 010 10           # words of length 1 to 9 (slow)
```

- `leo.py` contains the rules exactly as printed in the paper, and an exact image routine. `verify.py` contains the finite checks of Sections 1 to 4. It also tests every move of Section 2 on words of length 1 to 8 against the exact image of the rule itself.
- `independent/` is a second implementation, written without reusing any of the first program's code. Its output is in `independent/results.txt`. For P = 010 it finds T = 60 instead of 76, because it fills in unseen cells only where they are needed, which gives the adversary slightly less freedom. Both are valid upper bounds.

## Limits

- Both implementations were written by the same AI system, so they are not independent in the sense that two human groups would be.
- The result settles these three rules only. It gives no general decision procedure for LEO.
- Literature searches on 23 and 31 December 2026 found no earlier answer, and v2 was the latest version of the paper found. A search cannot exclude an unpublished one.
