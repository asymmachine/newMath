# Time–Space Dynamical Research Note：时间–空间联合权衡的分层猜想与审验

> **严格纪律声明**：本笔记所有结论严格按 **Machine-Verified / Conditional / Model-Restricted / Conjectural** 四级标注。严禁混淆“静态程序体积”与“单输入在线运行时间”，严禁将受限模型下界推广为一般算法下界或 $P \neq NP$。

---

## 一、统一资源轨迹与四类对象的严格隔离

在时间–空间分析中，以下 **4 类对象必须严格隔离，绝不混用**：

| 对象类型 | 精确定义 | 刻画的资源 |
|---|---|---|
| **1. 单条执行轨迹** | 固定单个输入 $x \in \{0,1\}^n$ 上的状态序列 $s_0(x) \to s_1(x) \to \dots \to s_{T(x)}(x)$ | 单输入**在线运行时间** $T(x)$ 与单步工作记忆位数 $S_t(x)$ |
| **2. 全前缀可达状态集** | 同一长度 $n$ 的全部前缀 $\rho \in \{0,1\}^t$ 在第 $t$ 层到达的状态集合 $\mathcal{R}_t$，活跃容量 $M_t := |\mathcal{R}_t|$ | 分层程序的**静态层宽**与**静态时空体积** $\sum_{t=0}^n M_t$（**非**单输入运行时间！） |
| **3. 残余语义商空间** | $Q_{F,\pi}(t)$，基数 $N_t := N_{F,\pi}(t)$（纯语义不变量，独立于算法与语法） | 跨前缀不可合并的最小状态数与无对数位熵 $2^b \le N_t$ |
| **4. 随机分布与期望量** | 随机硬币/随机转移诱导的分布 $\mu_t \in \Delta(\mathcal{S})$ 与首中时间分布 $\Pr[\tau \le T]$ | 随机算法成功概率、混合时间与期望命中时间 |

---

## 二、六个时间–空间动力学猜想的严审与修正

### 猜想 1：残余熵的时间–空间权衡

- **原始候选版**：$T \cdot 2^S \ge N$ 或 $T \cdot S \ge \log_2 N$。
- **反例审计**：
  1. **单遍分层 OBDD**：$T = n$ 固定，第 $t$ 层已强制 $2^S \ge N_t$，时间无法替代空间，不存在权衡。
  2. **击穿 $p \cdot 2^S \ge N$ 的最小反例**：对切分序 `EQ_m`（$N = 2^m$），$p$ 遍流式算法每遍校验 $S = \lceil m/p \rceil$ 比特，$p = 2, S = m/2$ 时 $(2^S)^p = 2^m = N$ 成立，但 $p \cdot 2^S = 2 \cdot 2^{m/2} < 2^m$（对所有 $m \ge 3$ 指数级失败！）。
  3. **击穿带反馈 $p \cdot S \ge \log_2 N_{F,\pi}(t)$ 的最小反例**：**Indexing 函数 `IND_k`**（数据在前、地址在后）满足 $N = 2^{2^k}$（$\log_2 N = 2^k$），但带反馈的 **2 遍**流式算法第 1 遍读出 $k$ 比特地址、第 2 遍读 1 比特数据，仅需 $S = k + 1$ 比特，故 $p \cdot S = 2(k+1) \ll 2^k = \log_2 N$！
- **修正版（两个严格成立的受限模型版本）**：
  - **版本 1A（无后缀反馈的多遍有序程序 `ObliviousMultiPassProgram n p`，Model-Restricted，可直接 Lean 化）**：
    $$\forall n, p, t \le n, S, b,\; \Big(\text{每遍第 } t \text{ 层工作状态数 } \le 2^S \;\land\; 2^b \le N_{F,\pi}(t)\Big) \implies N_{F,\pi}(t) \le (2^S)^p \;\land\; b \le p \cdot S.$$
  - **版本 1B（带反馈 $p$ 遍流式模型，Conditional）**：下界对象必须从单向 `residualClassCount` 替换为**双向通信复杂度** $D(F, \pi, t)$，此时 $(2p - 1) S \ge D(F, \pi, t)$（对 `IP_m` 和 `EQ_m` 给出 $p \cdot S = \Omega(m)$，避开 `IND_k` 反例）。

---

### 猜想 2：轨迹作用量桥梁（静态时空体积 vs 在线时间）

- **原始候选版**：$\sum_{t=0}^n \mathrm{layerWidth}(P, t) \ge \sum_{t=0}^n N_{F,\pi}(t)$。
- **审计结论**：
  - 对现有 `OrderedProgram n`，该不等式由 `ResidualEntropy.ordered_program_width_ge_residual_classes` 逐层求和**直接严格成立**！
  - **必须严守的口径**：左端 $\sum_t \mathrm{layerWidth}(P, t)$ 是**静态程序总规模（static space-time volume across all prefixes）**，**绝不是**单输入在线运行时间 $T(x)$！
  - 若要转换为在线算法的 $T \cdot \text{space}$ 关系，必须额外假设：(a) **Uniformity**（在线转移函数本身可紧凑生成，不把整张状态表免费存进非一致电路）；(b) **可达性与计数模型**（单输入只走一条长为 $n$ 的路径，无法自动推出单输入时间超过 $n$）。
- **二维资源张量（与 `BasisDynamics.cumulativeAction` 的正交对照）**：
  - 定义二维资源签名 `(intraTrajectoryAction, crossPrefixResidualVolume)`：
    - `BasisDynamics.cumulativeAction` = 单个公式沿单条消元序的**语法表示体积**；
    - `totalResidualVolume` = 跨所有前缀的**语义残余状态体积**。
  - 二者互不包含：`EQ_m`（2-SAT）语法消元体积多项式 $O(m^3)$ 但语义残余体积 $\ge 2^{m+1}-1$；不可满足 Tseitin 语义残余体积 $= 2E + 1$（每层 $N_t = 1$）但 CNF 语法消元体积满足 BSW 指数下界。

---

### 猜想 3：亚稳态逃逸的时间–记忆权衡

- **原始候选版**：$\Pr[\tau \le T] \le T \cdot 2^{S - \Delta}$。
- **反例审计**：
  1. 无结构假设时显然为假（1 步以概率 1 跳入吸收集 $A$ 的链使 $\Pr[\tau \le 1] = 1$）。
  2. 若直接假设“每个增强状态 $(x, m)$ 每步跳入 $A$ 的概率 $\le 2^{-\Delta}$”，则联合界直接给出 $\Pr[\tau \le T] \le T \cdot 2^{-\Delta}$（**根本不需要 $2^S$ 因子**，且近似于同义反复）。
- **修正版（非循环版本：Conductance / Stationary-Flow 记忆放大界，Conjectural / Conditional）**：
  - 设底层无记忆 Markov 链在亚稳集 $B$ 上有平稳分布 $\pi$ 与导出电导（conductance）$\Phi(B \to A) := \frac{\sum_{x \in B} \pi(x) P(x, A)}{\pi(B)} \le 2^{-\Delta}$。
  - 若记忆增强策略（$2^S$ 个内部记忆态）只能通过重加权访问分布使逃逸流至多放大 $2^S$ 倍（或至多记住 $2^S$ 个独立陷阱坐标），则从 $\pi|_B$ 出发满足 $\Pr[\tau \le T] \le T \cdot 2^{S - \Delta}$。
  - **标注**：当前列为 **Conjectural**（需严格概率与平稳电导框架，不作为本轮首个 Lean 原型）。

---

### 猜想 4：周期检测与状态容量

- **原始直觉**：“有限状态必然进入周期 $\implies$ 周期检测需要大空间”。
- **反例审计**：
  1. **基础鸽巢定理成立**：任何确定性状态机 $T : S \to S$（$|S| \le 2^b$）在 $2^b$ 步内必重复状态并永久进入周期；若未在 $|S|$ 步内终止则永不终止（**注：重启计数器、输入读写头位置、随机种子必须全部计入完整状态 $S$！**）。
  2. **“周期迫使大空间”为假**：**Floyd 龟兔赛跑算法**仅需 $O(1)$ 个状态副本（2 个指针）即可检测周期！
- **修正版（残余商闭合逃逸失败定理，Model-Restricted）**：
  - 困难不在于“检测周期”，而在于**“从周期中选择语义正确的逃逸方向”**。
  - 精确陈述：若有限状态求解器的转移算子 $T$（含所有低记忆逃逸/重启策略）在某个不包含任何接受态的不变子集 $C \subseteq S$ 上闭合（特别是 $C$ 中所有状态均映射到非接受的残余等价类），则从 $C$ 出发的轨道在 $|C|$ 步内必入循环且永不找到解。
  - **严格标注**：基础鸽巢周期定理虽可 15 行机器验证，但**明确不能推出任何算法困难性**（仅刻画终止/循环的组合边界）。

---

### 猜想 5：基底切换代价

- **原始候选版**：CNF $\to$ XOR/代数基底转换若涉及 $K$ 个独立约束，则 $T \cdot 2^S \ge K$。
- **反例审计**：
  1. **流式局部转换反例**：Tseitin CNF 由局部度 $\le \Delta$ 的顶点子句块组成，**流式转换器（Representation Transducer）** 逐块读入、逐条输出 $\mathbb{F}_2$ 线性方程，仅需 $S = O(\Delta) = O(1)$ 工作空间和 $T = O(n)$ 时间即可输出全部 $K = V$ 条独立方程！这里 $T \cdot 2^S = O(n)$ 是由于输出流本身长度为 $K$（**输入/输出大小下界不是计算下界！**）。
  2. **稀疏消元 / 隐式 oracle 表示**：在 succinct 或 oracle 表示下甚至无需显式写出全部 $K$ 条约束。
- **修正版（Representation Transducer 切面下界，Conditional）**：
  - 必须区分：(a) **显式流式输出**（无大空间下界）；(b) **在线单遍全局判定/随机查询**（必须在内存同时维护跨切面的不可合并语义状态）。仅在 (b) 模型下，空间受切面残余类/通信矩阵秩下界控制。
  - **标注**：列为 **Conditional / Conjectural**。

---

### 猜想 6：临界慢化与空间补偿

- **原始候选版**：$T \gtrsim (\log N - S) / \gamma$。
- **反例审计**：
  1. 若初始分布已 **warm-started** 在目标吸引盆内，$T = O(1)$，与 $\gamma \to 0$ 无关；
  2. 一般慢混合链的混合时间标度为 $\Theta(\gamma^{-1} \log(1/\pi_{\min}))$，记忆位数 $S$ 仅在“能把初始 KL 散度 / 熵从 $\log N$ 精确压低到 $\log N - S$”时才以线性减法项出现。
- **标注**：严格保留为 **Conjectural**，本轮不 Lean 化。

---

## 三、首个最小可证原型评分与选型

按你的评分优先级（非循环性 > 模型含义 > 复用 `ResidualEntropy`/`BasisDynamics` > 自然实例 > Lean 成本）：

| 候选原型 | 非循环性 | 模型含义清晰度 | 复用现有库 | 自然实例丰富度 | Lean 成本 | 总分 |
|---|---:|---:|---:|---:|---:|---:|
| **A：逐层求和体积下界（`totalResidualVolume ≤ P.totalSize`）+ B（有限状态周期定理）+ 1A（无反馈多遍有序程序权衡 $b \le p \cdot S$）** | **5** | **5**（明确标为静态体积 / 受限多遍模型） | **5**（直接复用 `ResidualEntropy`） | **5**（`IP_m`, `EQ_m` 好/坏序, `PAR_n`, 均给精确逐层求和！） | **5** | **25 / 25（首选 #1）** |
| C：纯图 Pebbling 空间–时间权衡 | 5 | 4 | 2（需新建 DAG pebbling 基础设施） | 3 | 3 | 17 / 25 |
| D：猜想 3 亚稳态电导概率界 | 4 | 3 | 1（需重型 Markov 概率库） | 2 | 2 | 12 / 25 |

**选型决定（`Mathmatica/TimeSpaceVolume.lean`）**：
不跳过基础项 A，而是将 **A（逐层静态时空体积下界 + 精确自然实例求和）+ B（有限状态确定性周期与非终止定理，附显式不推出困难声明）+ 1A（无反馈 $p$ 遍有序程序真实时间-空间权衡 $b \le p \cdot S$）** 精炼合入一个自包含、零冗余的最小模块！

### 自然实例检验表（全覆盖你的 5 类测试要求）
1. **`innerProductFn m`（切分序）**：不仅 $t = m$ 层有 $2^m$，对**所有 $0 \le t \le m$** 均有精确值 $N_{\mathrm{IP}_m, \mathrm{id}}(t) = 2^t$（显式区分后缀 `indicator`），逐层求和得**精确指数静态体积下界 `2 ^ (m + 1) - 1 ≤ P.totalSize`**，且在无反馈 $p$ 遍有序模型下严格给出 **`m ≤ p * S`**！
2. **`eqFn m`（好序 vs 坏序）**：切分序下对所有 $t \le m$ 有 $N_{\mathrm{EQ}_m, \mathrm{id}}(t) = 2^t$（静态体积 $\ge 2^{m+1} - 1$）；交错序下任意层 $\le 3$（总静态体积 $\le 3 (2m + 1)$，**线性 vs 指数体积分离**）！
3. **`parityFn n`（任意序）**：总静态体积 $\le 2 (n + 1)$（防伪基线）。
4. **Tseitin / XOR 与高效重算 DP（红队对照）**：在 docstring 与红队审计中显式注明——Tseitin 在 `BasisDynamics` 中语法体积大但语义残余体积为 $2E+1$；可重算 DP（如 `IND_k` 2 遍带反馈或 Floyd 周期检测）显式界定了本模块受限模型的边界。

---

## 四、第一名原型的精确 Lean 4 Theorem Signature 草案（`Mathmatica/TimeSpaceVolume.lean`）

```lean
namespace Mathmatica.TimeSpaceVolume

open Mathmatica.ResidualEntropy

/-! ### Part A: Static Space-Time Volume Bridge (Layer-by-Layer Sum) -/

/-- Total semantic residual volume `∑_{t=0}^n N_{F,π}(t)`. -/
noncomputable def totalResidualVolume {n : ℕ} (F : BoolFn n) (π : Equiv.Perm (Fin n)) : ℕ :=
  ∑ t : Fin (n + 1), residualClassCount F π t.val (Nat.le_of_lt_succ t.isLt)

/-- Static total size (space-time volume across all prefixes) of a layered `OrderedProgram`.
NOTE: This is static program volume, NOT single-input online running time. -/
def OrderedProgram.totalSize {n : ℕ} (P : OrderedProgram n) : ℕ :=
  ∑ t : Fin (n + 1), Fintype.card (P.State t)

/-- **Theorem A1 (Static Volume Lower Bound, Model-Restricted)**:
Every correct deterministic layered `OrderedProgram` respecting `π` satisfies
`totalResidualVolume F π ≤ P.totalSize`. -/
theorem ordered_program_totalSize_ge_residualVolume {n : ℕ}
    (P : OrderedProgram n) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectOrderedProgram P F π) :
    totalResidualVolume F π ≤ P.totalSize := sorry

/-- **Natural Instances for Static Volume**:
1. `innerProductFn m` (split order): `residualClassCount = 2 ^ t` for all `t ≤ m`,
   hence `2 ^ (m + 1) - 1 ≤ totalResidualVolume ≤ P.totalSize`.
2. `eqFn m`: `2 ^ (m + 1) - 1 ≤ totalResidualVolume` (split) vs `≤ 3 * (2 * m + 1)` (interleaved).
3. `parityFn n`: `totalResidualVolume ≤ 2 * (n + 1)` for EVERY variable order `π`. -/
theorem innerProduct_residualClassCount_prefix_eq (m t : ℕ) (ht : t ≤ m) :
    residualClassCount (innerProductFn m) (Equiv.refl (Fin (2 * m))) t (by omega) = 2 ^ t := sorry

theorem innerProduct_totalSize_ge (m : ℕ) (P : OrderedProgram (2 * m))
    (hCorr : CorrectOrderedProgram P (innerProductFn m) (Equiv.refl (Fin (2 * m)))) :
    2 ^ (m + 1) - 1 ≤ P.totalSize := sorry

theorem eq_interleaved_totalResidualVolume_le (m : ℕ) :
    totalResidualVolume (eqFn m) (interleavePerm m) ≤ 3 * (2 * m + 1) := sorry

theorem parity_totalResidualVolume_le (n : ℕ) (π : Equiv.Perm (Fin n)) :
    totalResidualVolume (parityFn n) π ≤ 2 * (n + 1) := sorry

/-! ### Part B: Finite-State Deterministic Cycle Theorem (Does NOT Imply Hardness) -/

/-- **Theorem B1 (Finite-State Cycle Theorem)**:
Any deterministic transition `T : S → S` on a finite state space `S` repeats a state within
`Fintype.card S` steps and enters a permanent periodic cycle thereafter.
NOTE: Restart counters, head positions, and PRNG seeds must be included in `S`.
This theorem does NOT imply algorithmic hardness (Floyd cycle detection uses `O(1)` copies). -/
theorem finite_state_enters_cycle {S : Type*} [Fintype S] (T : S → S) (s₀ : S) :
    ∃ i j, i < j ∧ j ≤ Fintype.card S ∧ T^[i] s₀ = T^[j] s₀ := sorry

theorem finite_state_periodic_tail {S : Type*} [Fintype S] (T : S → S) (s₀ : S)
    {i j : ℕ} (hEq : T^[i] s₀ = T^[j] s₀) :
    ∀ k : ℕ, T^[i + k] s₀ = T^[j + k] s₀ := sorry

/-! ### Part C: Feedback-Free Multi-Pass Ordered Program Time–Space Tradeoff (Conjecture 1A) -/

/-- A `p`-pass feedback-free (oblivious) ordered program: runs `p` independent ordered passes
each with state space `PassState r t`, and combines the `p` final pass states to output a bit.
(Explicitly excludes suffix-to-prefix feedback, which is broken by `IND_k` in 2 passes.) -/
structure ObliviousMultiPassProgram (n p : ℕ) where
  pass : Fin p → OrderedProgram n
  combine : (∀ r : Fin p, (pass r).State ⟨n, Nat.lt_succ_self n⟩) → Bool

/-- **Theorem C1 (Feedback-Free Multi-Pass Time–Space Tradeoff, Model-Restricted)**:
If each pass has layer-`t` width at most `M`, then `N_{F,π}(t) ≤ M ^ p`.
Consequently, if `2 ^ b ≤ N_{F,π}(t)` and `M ≤ 2 ^ S`, then `b ≤ p * S`! -/
theorem oblivious_multipass_width_tradeoff {n p M : ℕ}
    (P : ObliviousMultiPassProgram n p) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectObliviousMultiPass P F π) (t : ℕ) (ht : t ≤ n)
    (hM : ∀ r : Fin p, Fintype.card ((P.pass r).State ⟨t, Nat.lt_succ_of_le ht⟩) ≤ M) :
    residualClassCount F π t ht ≤ M ^ p := sorry

theorem oblivious_multipass_bit_tradeoff {n p b S : ℕ}
    (P : ObliviousMultiPassProgram n p) (F : BoolFn n) (π : Equiv.Perm (Fin n))
    (hCorr : CorrectObliviousMultiPass P F π) (t : ℕ) (ht : t ≤ n)
    (hEnt : EntropyBitsAtLeast F π t ht b)
    (hS : ∀ r : Fin p, Fintype.card ((P.pass r).State ⟨t, Nat.lt_succ_of_le ht⟩) ≤ 2 ^ S) :
    b ≤ p * S := sorry

end Mathmatica.TimeSpaceVolume
```

---

### 下一步执行方案（待你确认）

按你的交付纪律，**尚未写入任何 Lean 文件，也尚未启动任何 SubAgent**。等你审阅本 Research Note 并确认后，我将只启动 **2 个并行 SubAgent**：
1. **红队 SubAgent**：专门攻击 `TimeSpaceVolume` 的 4 个薄弱点——时间能否通过并行宽度隐藏、空间能否通过重算/反馈替代（验证 `IND_k` 边界）、有限状态是否漏计输入头/重启计数器/随机种子、以及 `innerProduct_residualClassCount_prefix_eq` 在 `t = 0` 或 `m = 0` 处的边界；
2. **最小原型 SubAgent**：实现并机器验证 `Mathmatica/TimeSpaceVolume.lean`（Part A 静态时空体积 + 精确自然实例 + Part B 有限状态周期定理 + Part C 无反馈多遍时间–空间权衡 `b ≤ p * S`，0 error / 0 warning / 0 `sorry`）。
