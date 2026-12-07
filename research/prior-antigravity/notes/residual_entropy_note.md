# Residual Entropy Research Note：抗状态合并的残余商轨道熵 → 有序模型宽度/空间下界

> **严格口径声明**：本笔记研究的是**固定变量序确定性计算模型**（ordered / layered read-once branching program、OBDD、带完美缓存的固定序 DPLL）。所有结论均严格限定在该模型类内；必须区分“已机器验证”“条件定理”“模型受限结论”与“经验猜想”，绝不将其推广为一般算法、一般 CDCL 或 $P \neq NP$。

---

## 一、残余子问题商动力系统与无对数熵定义

设布尔函数 $F : (\mathrm{Fin}\;n \to \mathrm{Bool}) \to \mathrm{Bool}$，固定变量顺序 $\pi \in S_n$（`Equiv.Perm (Fin n)`），深度 $t \le n$。

### 1.1 核心对象定义表

| 概念 | 数学 / Lean 4 精确定义 | 说明 |
|---|---|---|
| **前缀与后缀拼接** `glue` | `glue π t (ρ : Fin t → Bool) (τ : Fin (n - t) → Bool) : Fin n → Bool`：对 $i \in \mathrm{Fin}\;n$，令 $k = (\pi^{-1} i).\mathrm{val}$；若 $k < t$ 取 $\rho(k)$，否则取 $\tau(k - t)$ | 按变量序 $\pi$ 将前 $t$ 个变量赋值 $\rho$ 与后 $n-t$ 个变量赋值 $\tau$ 无损拼接 |
| **残余函数** `residualFn` | `residualFn F π t ρ := fun τ => F (glue π t ρ τ)` | 纯语义对象，完全消除 CNF 语法冗余与重言式干扰 |
| **残余语义等价** `residualEquivalent` | `residualEquivalent F π t ρ₁ ρ₂ : Prop := ∀ τ, residualFn F π t ρ₁ τ = residualFn F π t ρ₂ τ` | 严格构成 `Fin t → Bool` 上的等价关系 `Equivalence` |
| **残余商空间** $Q_{F,\pi}(t)$ | `ResidualQuotient F π t := Quotient (residualSetoid F π t)` | 语义不等价残余子问题的最小无损状态集合 |
| **残余等价类数** $N_{F,\pi}(t)$ | `residualClassCount F π t := (Finset.univ.image (residualFn F π t)).card`（可证等于 `Fintype.card (ResidualQuotient F π t)`） | 抗语法状态合并的精确不变量 |
| **残余商转移算子** | 对 $q = [\rho] \in Q_{F,\pi}(t)$ 与 $b \in \mathrm{Bool}$，良定义转移 $\delta_t(q, b) := [\rho \cdot b] \in Q_{F,\pi}(t + 1)$ | 由 `residualEquivalent` 对前缀延拓的同余性保证良定义（构成**商动力系统**！） |
| **无对数熵谓词** | `EntropyBitsAtLeast F π t b : Prop := 2 ^ b ≤ residualClassCount F π t` | 避免实数对数，直接用于 Lean 4 整数算术证明 |
| **峰值残余类数** | `peakResidualClasses F π := (Finset.range (n + 1)).sup (residualClassCount F π)` | 派生对数记号：$H_{F,\pi}(t) := \log_2 N_{F,\pi}(t)$（仅作注释解释，不进核心定理） |

> **反循环核查**：`residualEquivalent` 仅由输入函数 $F$ 的真值表与变量序 $\pi$ 定义，**完全不提及**任何分支程序、OBDD、缓存表或证明规模，零循环论证。

---

## 二、经典接口的精确关系对比

固定布尔函数 $F$、变量序 $\pi$ 与切分深度 $t \le n$：

| 经典概念 | 与 $N_{F,\pi}(t)$ 的精确数学关系 | 依赖性 |
|---|---|---|
| **Myhill–Nerode 残余等价类数** | **精确相等**（$= N_{F,\pi}(t)$） | 依赖 $\pi$ 与 $t$；基底无关 |
| **Subfunction width（第 $t$ 层不同子函数数）** | **精确相等**（$= N_{F,\pi}(t)$） | 依赖 $\pi$ 与 $t$；基底无关 |
| **单向通信矩阵 $M_{F,\pi,t}$ 不同行数** | **精确相等**（$= N_{F,\pi}(t)$），故确定性单向通信复杂度 $D^{\to}(F,\pi,t) = \lceil \log_2 N_{F,\pi}(t) \rceil$ | 依赖 $\pi$ 与 $t$；基底无关 |
| **严格分层有序分支程序（Layered OBP）第 $t$ 层宽度** | **紧下界**：对任意正确分层 OBP $P$ 有 $N_{F,\pi}(t) \le \mathrm{layerWidth}(P, t)$，且由商系统 $Q_{F,\pi}$ 实现等号 | 依赖 $\pi$ |
| **简化 OBDD（允许跳层）第 $t$ 层宽度** | 若允许边跨越第 $t$ 层，则“穿过第 $t$ 层的边/目标节点数” $\ge N_{F,\pi}(t)$（标准 Sieling–Wegener / Bryant 唯一规范 OBDD 定理） | 依赖 $\pi$ |
| **固定变量序 DPLL + 完美缓存** | 在深度 $t$ 的所有前缀评估中，任意语义不等价的 $\rho_1 \not\equiv_F \rho_2$ **不能映射到同一个缓存键**（否则在区分后缀 $\tau$ 上输出相同答案而出错），故缓存键数 $\ge N_{F,\pi}(t)$、内存比特数 $\ge \lceil \log_2 N_{F,\pi}(t) \rceil$ | 依赖 $\pi$；仅限固定序、无基底切换的语义缓存模型 |

### 三个核心非循环桥接结论（针对有序确定性模型）
1. **单射性桥接**（`ordered_program_layer_injective_on_residual_classes`）：对任意正确计算 $F$ 且遵循顺序 $\pi$ 的确定性分层有序程序 $P$，其第 $t$ 层状态映射 $\rho \mapsto \mathrm{runLayer}(P, t, \rho)$ 若满足 $\mathrm{runLayer}(P, t, \rho_1) = \mathrm{runLayer}(P, t, \rho_2)$，必有 `residualEquivalent F π t ρ₁ ρ₂`（即诱导商空间 $Q_{F,\pi}(t)$ 到第 $t$ 层状态集的**单射**）。
2. **宽度与总规模下界**（`ordered_program_width_ge_residual_classes` & `ordered_program_size_ge_peak`）：
   $$N_{F,\pi}(t) \le \mathrm{layerWidth}(P, t), \qquad \mathrm{peakResidualClasses}(F, \pi) \le \mathrm{maxWidth}(P) \le \mathrm{totalSize}(P).$$
3. **内存位宽下界**：若第 $t$ 层状态用 $b$ 比特编码（`State t = Fin b → Bool`）且 `EntropyBitsAtLeast F π t b'`，则 $b' \le b$。

---

## 三、强 / 中 / 弱猜想分层与红队反例矩阵

### 3.1 猜想分层
- **强版（错误！）**：若存在某顺序 $\pi$ 使 $N_{F,\pi}(t) \ge 2^{\Omega(n)}$，则 $F$ 不存在多项式时间求解算法。
  - *证伪*：`EQ_m` 与 `IP_m` 在切分序下有 $N = 2^m$，但均在 $O(m)$ 时间内可解。
- **中版（仅限任意序 OBDD / Read-Once 确定性模型，成立但需取 $\min_\pi$）**：对固定函数族 $F_n$，任意变量序 OBDD 的最小规模满足 $\mathrm{OBDD}(F_n) \ge \min_{\pi \in S_n} \mathrm{peakResidualClasses}(F_n, \pi)$（如 Hidden Weighted Bit `HWB_n` 在**一切**变量序下均有 $2^{\Omega(n)}$ 下界，但仍在 $P$ 内）。
- **弱版（模型受限、100% 严格可机器验证）**：对固定变量序 $\pi$，任意遵循 $\pi$ 的确定性分层有序分支程序（含带完美缓存的固定序 DPLL 决策模型）的宽度、状态数与记忆位宽严格受 $N_{F,\pi}(t)$ 下界控制；且在显式函数 `IP_m` 与 `EQ_m` 上可构造具体区分后缀 witness 证得 $N = 2^m$。

### 3.2 红队反例矩阵

| 攻击向量 / 经典反例 | 能否击穿强版？ | 能否击穿固定序确定性弱版？ | 精确原因与边界教训 |
|---|---|---|---|
| **XOR-SAT / 高斯消元** | **击穿** | **不击穿**（但高斯消元不在本模型内） | 高斯消元不是固定序 read-once 分支程序，它通过 $\mathbb{F}_2$ 行消元跨变量全局改写方程 |
| **2-SAT（如 `EQ_m(x, y) = ⋀(x_i ↔ y_i)`）** | **击穿** | **不击穿**（恰为弱版的显式实例！） | `EQ_m` 本身是 2-SAT，在切分序 $(x,y)$ 下有 $2^m$ 个语义等价类，而在交错序 $(x_1,y_1,\dots)$ 下仅有 $\le 2$ 个！严厉警示：**固定序 OBDD 下界绝不等于一般算法难解** |
| **Parity `PAR_n`** | 不适用 | **防伪检验通过** | 朴素搜索树叶数为 $2^n$，但本定义下对**任意** $\pi$ 与 $0 < t < n$ 有 $N_{\mathrm{PAR},\pi}(t) = 2$，成功消除伪熵 |
| **Equality `EQ_m` vs 随机化** | **击穿** | **不击穿确定性；击穿随机模型** | 随机单向通信协议用多项式指纹仅需 $O(\log m)$ 比特即可判断 `EQ_m`；而 **`IP_m`（模 2 内积）即使对随机单向通信仍需 $\Omega(m)$ 比特**！ |
| **Indexing `IND_k` vs 非固定序（FBDD）** | **击穿** | **击穿非固定序模型** | 先读地址再读数据仅需 $O(k)$ 宽度，先读数据再读地址需 $2^{2^k}$ 宽度 |
| **非确定性（Nondeterminism）** | **击穿** | **击穿非确定性模型** | `NEQ_m`（不等式）的非确定性 OBDD 仅需 $O(m)$ 宽度（猜一个不等坐标），而确定性需 $2^m$ |
| **Canonicalization / 基底切换** | **击穿** | **超出有序模型范围** | 预处理阶段重排变量序 $\pi$ 可把 `EQ_m` 从 $2^m$ 坍缩到 $2$ |

---

## 四、与现有 `BasisDynamics` 的对接分析（不修改已有模块）

将 `BasisDynamics.lean` 中的单轨迹消元推广为**前缀森林上的残余商动力系统**：

- **`ElimDynamics`（单轨迹）**：沿顺序 `vs` 维护一条语法状态轨迹 $F_0 \to F_1 \to \dots \to F_n$，度量 `cumulativeAction` 与 `maxWidthTrace`。
- **`ResidualQuotientDynamics`（前缀商森林）**：沿顺序 $\pi$ 维护每层的语义商状态集合 $Q_{F,\pi}(t)$ 及双分支确定转移 $\delta_t : Q_{F,\pi}(t) \times \mathrm{Bool} \to Q_{F,\pi}(t + 1)$，度量 `residualClassCount` 与 `peakResidualClasses`。

**二者是否存在单向蕴含？——否，它们是严格互补的两个独立维度！**
1. **`cumulativeAction` 小、但 `peakResidualClasses` 指数大**：2-SAT 公式 `EQ_m` 在 CNF 消元下宽度恒 $\le 2$（`cumulativeAction` 为多项式 $O(m^3)$），但在切分序 $(x, y)$ 下 `peakResidualClasses = 2^m`！
2. **`peakResidualClasses` 极小、但 `cumulativeAction` 指数大**：不可满足的扩展图 Tseitin 公式语义恒为 `false`，因此 `peakResidualClasses = 1`，但在 CNF 消元下 `cumulativeAction` 满足 BSW 指数下界（`BasisDynamics.tseitin_basis_dynamics_separation`）！
- **结论**：`cumulativeAction` 度量**单轨迹内部语法/基底膨胀**，`peakResidualClasses` 度量**跨前缀的语义不可合并性**；两者共同构成求解动力系统的正交坐标。

---

## 五、候选自然实例对比与评分（均构造显式区分后缀 witness）

| 自然实例 | $N_{F,\pi}(t)$ 精确值 | 区分后缀 witness 构造 | 抵抗随机化？ | Lean 形式化负担 | 总评 |
|---|---|---|---|---|---|
| **1. `PAR_n`（奇偶性）** | 对一切 $\pi$、$0 < t < n$ 恒为 $2$ | 反例检验：仅 2 个等价类（前缀奇偶和为 `false` / `true`），直接验证去冗余能力 | — | 极低（~20 行） | **必选防伪基线** |
| **2. `IP_m`（模 2 内积 $\bigoplus_{i<m} x_i \land y_i$）** | 切分序 $\pi = \mathrm{id}, t = m$ 时**精确 $= 2^m$** | 若 $\rho_1 \neq \rho_2$，取 $i$ 使 $\rho_1(i) \neq \rho_2(i)$，令 $\tau := \mathbf{1}_i$（仅第 $i$ 位为 `true`），立得 `IP(ρ₁, τ) = ρ₁ i ≠ ρ₂ i = IP(ρ₂, τ)` | **是**（即使随机通信仍需 $\Omega(m)$ 比特） | 极低（~35 行） | **首选指数主实例（#1）** |
| **3. `EQ_m`（相等性 $\bigwedge_{i<m} (x_i = y_i)$）** | 切分序 $\mathrm{id}, t = m$ 时**精确 $= 2^m$**；交错序下任意 $t$ 时**$\le 3$**（偶数层 $\le 2$） | 切分序取 $\tau := \rho_1$，有 `EQ(ρ₁, ρ₁) = true ≠ false = EQ(ρ₂, ρ₁)` | 否（随机指纹 $O(\log m)$） | 极低（~40 行） | **首选序敏感对比实例（#2）** |
| **4. `HWB_n`（Hidden Weighted Bit）** | 对**一切** $\pi$ 有 $\max_t N = 2^{\Omega(n)}$ | 需对任意置换 $\pi$ 做组合计数/平均论证（Bryant 1991） | 否（仍在 $P$ 内） | 高（~300+ 行） | 后续进阶靶点 |

**选型决定**：最小原型 `Mathmatica/ResidualEntropy.lean` 同时纳入 **`PAR_n`（防伪基线 $= 2$）+ `IP_m`（指数下界 $= 2^m$）+ `EQ_m`（切分序 $= 2^m$ vs 交错序 $\le 3$ 的序敏感分离）**！三者全部给出显式区分后缀 witness（绝不假设 `pairwise distinguishable`），且代码体量精炼可控。

---

## 六、精确 Lean 4 Theorem Signature 草案（`Mathmatica/ResidualEntropy.lean`）

```lean
namespace Mathmatica.ResidualEntropy

/-- A Boolean function on `n` variables. -/
abbrev BoolFn (n : ℕ) := (Fin n → Bool) → Bool

/-- Glue a prefix assignment `ρ` (first `t` variables under `π`) and a suffix assignment `τ`
(remaining `n - t` variables under `π`) into a full assignment on `Fin n`. -/
def glue {n : ℕ} (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n)
    (ρ : Fin t → Bool) (τ : Fin (n - t) → Bool) : Fin n → Bool := ...

/-- Residual Boolean function obtained by fixing the first `t` variables under `π` to `ρ`. -/
def residualFn {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n)
    (ρ : Fin t → Bool) : (Fin (n - t) → Bool) → Bool :=
  fun τ => F (glue π t ht ρ τ)

/-- Semantic residual equivalence (Myhill–Nerode equivalence at layer `t`). -/
def residualEquivalent {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n)
    (ρ₁ ρ₂ : Fin t → Bool) : Prop :=
  ∀ τ : Fin (n - t) → Bool, residualFn F π t ht ρ₁ τ = residualFn F π t ht ρ₂ τ

/-- Quotient space `Q_{F,π}(t)` of semantically distinct residual subproblems at depth `t`. -/
def ResidualQuotient {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) : Type :=
  Quotient (residualSetoid F π t ht)

/-- Exact count `N_{F,π}(t)` of semantically distinct residual subproblems at depth `t`. -/
noncomputable def residualClassCount {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (t : ℕ) (ht : t ≤ n) : ℕ :=
  (Finset.univ.image (residualFn F π t ht)).card

/-- Log-free entropy lower bound: `2 ^ b ≤ N_{F,π}(t)`. -/
def EntropyBitsAtLeast {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (t : ℕ) (ht : t ≤ n) (b : ℕ) : Prop :=
  2 ^ b ≤ residualClassCount F π t ht

/-- Peak residual class count across all layers `0 ≤ t ≤ n`. -/
noncomputable def peakResidualClasses {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin (n + 1))).sup (fun t => residualClassCount F π t.val (Nat.le_of_lt_succ t.isLt))

/-- A deterministic layered ordered branching program (OBP / fixed-order cached decision model)
respecting variable order `π`. -/
structure OrderedProgram (n : ℕ) where
  State : Fin (n + 1) → Type
  [fintypeState : ∀ t, Fintype (State t)]
  init : State ⟨0, Nat.zero_lt_succ n⟩
  trans : ∀ (t : Fin n), State ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ → Bool →
    State ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩
  output : State ⟨n, Nat.lt_succ_self n⟩ → Bool

/-- Run `P` through the first `t` layers on prefix `ρ`. -/
def OrderedProgram.runPrefix {n : ℕ} (P : OrderedProgram n) (t : ℕ) (ht : t ≤ n)
    (ρ : Fin t → Bool) : P.State ⟨t, Nat.lt_succ_of_le ht⟩ := ...

/-- Correctness of `P` for computing `F` under variable order `π`. -/
def CorrectOrderedProgram {n : ℕ} (P : OrderedProgram n) (F : BoolFn n)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, P.output (P.runPrefix n le_rfl (fun i => x (π i))) = F x

/-- **Bridge Theorem 1 (Injectivity on Residual Quotient)**:
If `P` correctly computes `F` under `π`, then two prefixes reaching the same layer-`t` state
must be semantically residual-equivalent (inducing an injection on `ResidualQuotient`). -/
theorem ordered_program_layer_injective_on_residual_classes {n : ℕ}
    (P : OrderedProgram n) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectOrderedProgram P F π) (t : ℕ) (ht : t ≤ n)
    {ρ₁ ρ₂ : Fin t → Bool}
    (hEq : P.runPrefix t ht ρ₁ = P.runPrefix t ht ρ₂) :
    residualEquivalent F π t ht ρ₁ ρ₂ := sorry

/-- **Bridge Theorem 2 (Layer Width Lower Bound)**:
Any correct deterministic ordered program respecting `π` has layer-`t` width at least `N_{F,π}(t)`. -/
theorem ordered_program_width_ge_residual_classes {n : ℕ}
    (P : OrderedProgram n) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectOrderedProgram P F π) (t : ℕ) (ht : t ≤ n) :
    residualClassCount F π t ht ≤ Fintype.card (P.State ⟨t, Nat.lt_succ_of_le ht⟩) := sorry

/-- **Bridge Theorem 3 (Memory Bitwidth Lower Bound)**:
If `2 ^ b ≤ N_{F,π}(t)` and layer `t` states are encoded in `k` bits, then `b ≤ k`. -/
theorem ordered_program_bitwidth_ge_of_entropy {n b k : ℕ}
    (P : OrderedProgram n) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectOrderedProgram P F π) (t : ℕ) (ht : t ≤ n)
    (hEnt : EntropyBitsAtLeast F π t ht b)
    (hCard : Fintype.card (P.State ⟨t, Nat.lt_succ_of_le ht⟩) ≤ 2 ^ k) :
    b ≤ k := sorry

/-- **Sanity Check (Parity)**: Under ANY variable order `π`, Parity has at most `2` residual classes. -/
theorem parity_residualClassCount_le_two (n : ℕ) (π : Equiv.Perm (Fin n)) (t : ℕ) (ht : t ≤ n) :
    residualClassCount (parityFn n) π t ht ≤ 2 := sorry

/-- **Explicit Exponential Witness (`IP_m`, Inner Product mod 2)**:
Under split order `Equiv.refl (Fin (2 * m))`, `N_{IP_m, id}(m) = 2 ^ m`, forcing any correct
ordered program respecting `id` to have layer-`m` width at least `2 ^ m` and memory `≥ m` bits. -/
theorem innerProduct_residualClassCount_eq (m : ℕ) :
    residualClassCount (innerProductFn m) (Equiv.refl (Fin (2 * m))) m (by omega) = 2 ^ m := sorry

theorem innerProduct_ordered_program_width_ge (m : ℕ)
    (P : OrderedProgram (2 * m))
    (hCorr : CorrectOrderedProgram P (innerProductFn m) (Equiv.refl (Fin (2 * m)))) :
    2 ^ m ≤ Fintype.card (P.State ⟨m, by omega⟩) := sorry

/-- **Explicit Order-Sensitivity Witness (`EQ_m`)**:
Under split order `id`, `N_{EQ_m, id}(m) = 2 ^ m`; under interleaved order `interleavePerm m`,
every even layer `2 * j` has at most `2` residual classes (and every layer has at most `3`). -/
theorem eq_split_residualClassCount_eq (m : ℕ) :
    residualClassCount (eqFn m) (Equiv.refl (Fin (2 * m))) m (by omega) = 2 ^ m := sorry

theorem eq_interleaved_residualClassCount_le (m : ℕ) (t : ℕ) (ht : t ≤ 2 * m) :
    residualClassCount (eqFn m) (interleavePerm m) t ht ≤ 3 := sorry

end Mathmatica.ResidualEntropy
```

---

### 下一步执行方案（待你确认）

按你的工作纪律，**尚未写入任何 Lean 文件，也尚未启动任何 SubAgent**。等你审阅本 Research Note 并确认后，我将只启动 **2 个并行 SubAgent**：
1. **红队 SubAgent**：专攻 `OrderedProgram` 与 `ResidualQuotient` 模型中的状态合并、基底切换、随机/非确定模型反例、`glue` 索引边界及 `eq_interleaved_residualClassCount_le`（核查奇数层精确最大宽度是 `3` 还是 `4`！）；
2. **最小原型 SubAgent**：实现 `Mathmatica/ResidualEntropy.lean`（商系统 + `OrderedProgram` 三个桥接定理 + `parityFn`、`innerProductFn`、`eqFn` 显式 witness 实例，0 error / 0 warning / 0 `sorry`）。
