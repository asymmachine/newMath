# Dynamical Bridging Research Note：从求解动力系统到算法/证明复杂性

> **研究纪律**：
> 1. 严禁循环论证（不得把“复杂度下界成立”改名包装成动力学参数）；
> 2. 所有命题必须显式参数化为 $(F, B, A)$（问题实例、表示基底、求解算法/策略）；
> 3. 未经红队通过，绝不宣称“闭环”“解决 $P \text{ vs } NP$”或“无条件指数下界”。

---

## 一、上一阶段结论的口径修正

对上一阶段 `Mathmatica/TseitinExpander.lean` 及相关模块的结论做如下严格纠偏：

1. **降格为“条件参数化一般 DAG-resolution 下界定理”**：
   - `TseitinExpander.tseitin_expander_cdcl_lower_bound` 当前接收外部假设 `IsEdgeExpander G c_exp q`、`0 < c_exp`、参数不等式 `q * (max Δ k + r + 1) ≤ c_exp * T`、自由参数 `k, r, T` 以及一个**既有**反驳 `π`（`IsDAGRefutation (tseitinCNF G χ) π`）。
   - 因此，它**不是**“显式自然公式族的无条件指数下界”，而是**条件参数化一般 DAG-resolution 下界定理**。
2. **显式区分“反驳存在则很大”与“确有反驳且都很大”**：
   - 当前 `TseitinExpander.lean` 尚未形式化 `OddTotalCharge χ → ¬ Satisfiable (tseitinCNF G χ)` 与“存在至少一条 DAG 反驳”的完备性对接，也尚未在 Lean 中构造一个满足 `IsEdgeExpander G c_exp q` 与有界度 $\Delta$ 的显式无限图族 $\{G_m\}$。
   - 若 $\chi \equiv \mathrm{false}$，`tseitinCNF G χ` 可满足，`IsDAGRefutation` 为空类型，原定理此时呈**空真（vacuously true）**。
3. **严格术语边界**：
   - 在尚未形式化“具体 CDCL 配置 $\to$ 一般 DAG resolution”的 p-模拟定理前，统一只称 **general DAG-resolution 下界**，不再称为“工业级 CDCL 下界”。
4. **当前优先级**：上述三项缺口记为后续验证靶点，暂不优先修补；当前主线切回**动力系统复杂性 $\to$ 算法求解能力/证明复杂度**的真正桥梁。

---

## 二、统一求解动力系统框架（Lean 4 定义表）

为避免混淆“问题固有复杂度”与“特定基底 $B$ + 算法 $A$ 的演化复杂度”，将全部对象显式参数化为 `(F, B, A)`：

| 概念 | Lean 4 精确类型草案 | 含义与作用 |
|---|---|---|
| **表示基底** `Basis` | `structure Basis where Rep : ℕ → Type; Eval : ∀ {n}, Rep n → (Fin n → Bool) → Prop` | 语法表示（如 `CNFBasis`、`F2LinearBasis`、`HornBasis`）及其语义满足关系 |
| **基底变换** `BasisTransform` | `structure BasisTransform (B₁ B₂ : Basis) where map : ∀ {n}, B₁.Rep n → B₂.Rep n; equisat : ...; polyOverhead : ...` | 显式刻画多项式可计算的基底切换及其膨胀成本 |
| **求解器状态** `SolverState` | `structure SolverState (B : Basis) (n : ℕ) where rep : B.Rep n; assign : Fin n → Option Bool; active : ...; learned : ...; ctrl : Ctrl` | 区分工作公式表示、部分赋值、活动约束、已学习信息与控制状态（如重启计数器、消元游标） |
| **非确定/确定转移** `Step` / `T` | `Step (B : Basis) (A : Alg) : SolverState B n → SolverState B n → Prop`；确定特例 `T : SolverState B n → SolverState B n` | 统一容纳确定性重整化、DPLL/CDCL、局部搜索与随机游走 |
| **终止与判定** | `IsAccept : SolverState B n → Prop`、`IsReject : SolverState B n → Prop`、`IsTerminal s := IsAccept s ∨ IsReject s` | 区分接受（找到解）、拒绝（推出矛盾）与运行中状态 |
| **轨道与长度** `Trajectory` | `def Trajectory (T : S → S) (s₀ : S) (t : ℕ) : S := T^[t] s₀`；`orbitLength` 为首次抵达 `IsTerminal` 的最小 `t` | 精确定义算法运行时间 = 轨道首次终止步数 |
| **可达状态集** `Reachable` | `def Reachable (Step : S → S → Prop) (s₀ : S) (t : ℕ) : Set S`（长度 $\le t$ 步可达集合） | 用于定义分支熵、状态合并数与空间复杂度 |
| **粗粒化/重整化算子** `R_B` | `structure RGOp (B : Basis) where step : ∀ {n}, Fin n → B.Rep n → B.Rep n; equisat : ...` | 在基底 `B` 下消去自由度的实空间重整化转移（如 CNF 的 `decimateVar` vs $\mathbb{F}_2$ 的 `gaussElimVar`） |
| **可观测量与度量** | `repSize : B.Rep n → ℕ`、`stateSize : SolverState B n → ℕ`、`localWidth : B.Rep n → ℕ`、`branching : S → ℕ`、`Obs : S → ℕ` | 均取自然数或有理数以利于 Lean 4 无损算术证明 |
| **对称群作用** | `MulAction (Aut B F) (SolverState B n)`（仅由保持语法表示 `F` 不变的置换群诱导） | 严格区分语法自同构群与语义对称群 |

---

## 三、四个核心猜想的强 / 中 / 弱版本与反例严审

### 猜想 A：基底相对的重整化 Lyapunov 指数 / 乘法增长率

给定基底 $B$ 与重整化算子 $R_B$，沿变量消元序 $\pi = (v_0, \dots, v_{n-1})$ 得到轨迹 $F_0 = F,\; F_{t+1} = R_B(v_t, F_t)$。
- **对数版本**：$L_B(F, \pi, t) = \log(\mathrm{size}_B(F_t) + 1) - \log(\mathrm{size}_B(F_0) + 1)$，$\lambda_B(F, \pi) = \limsup_{t} \frac{L_B(F, \pi, t)}{t}$。
- **Lean 友好无对数版本（乘法增长 / 累积作用量）**：
  - 局部增长因子：$g_B(F, \pi, t) := \frac{\mathrm{size}_B(F_{t+1}) + 1}{\mathrm{size}_B(F_t) + 1}$（整数形式比较 $\mathrm{size}_B(F_{t+1}) \ge \gamma \cdot \mathrm{size}_B(F_t)$）；
  - 累积作用量（Cumulative Action）：$\mathcal{A}_B(F, \pi) := \sum_{t=0}^{n} \mathrm{size}_B(F_t)$ 与轨迹峰值宽度 $W_B(F, \pi) := \max_{t \le n} \mathrm{width}_B(F_t)$。

| 版本 | 精确陈述 | 审计判定 |
|---|---|---|
| **强版（错误！）** | 存在固定基底 $B$，使得 $F \in \mathrm{NP\text{-}hard} \iff \forall \pi, \lambda_B(F, \pi) > 0$。 | **证伪**：Tseitin 公式在 CNF 基下正增长、在 $\mathbb{F}_2$ 基下零膨胀（$\lambda_{\mathbb{F}_2} \le 0$），且单条轨迹 $\lambda_B > 0$ 不能直接等价于所有证明系统的规模下界。 |
| **中版（开放但合理）** | 对固定基底 $B$ 与该基底下的消元动力学 $R_B$：$\min_\pi \mathcal{A}_B(F, \pi)$ 刻画 $R_B$ 类求解器的精确时间下界；并且对满足完备性的归结基底，$W_{\mathrm{CNF}}(F, \pi) \ge w_{\mathrm{res}}(F \vdash \bot)$。 | **中间桥梁**：把“单条轨迹增长”升级为“**对所有消元序 $\pi$ 取极小后的轨迹累积作用量 $\mathcal{A}_{\mathrm{CNF}}(F, \pi)$**”，并利用 DP 轨迹生成的子句列表本身是一条合法 `IsDAGRefutation`，从而**直接受 `BSWDAGFull` 的一般 DAG-resolution 下界控制**！ |
| **弱版（可立即形式化！）** | 在同一 Tseitin 实例 $(G, \chi)$ 与同一消元序 $\pi$ 上：$\mathbb{F}_2$ 基底下高斯消元轨迹单调不增（$\mathrm{size}_{\mathbb{F}_2}(F_t) \le V$，零膨胀 $\lambda_{\mathbb{F}_2} \le 0$）；而 CNF 基底下 Davis–Putnam 轨迹（若 $G$ 为正边扩展图且 $\chi$ 不可满足）的**峰值宽度**必 $\ge W$ 且**累积生成子句数**必满足 BSW 下界 $(2E)^r \le (2E-k)^r \cdot \mathcal{A}_{\mathrm{CNF}}$。 | **极高可行性（第一名原型候选）**。 |

---

### 猜想 B：动力学分支熵 / 轨道熵 $\to$ width / space / 时间

定义长度 $t$ 内相互可区分的可达状态数 $N_F(t)$ 与分支熵 $h_F = \limsup_t \frac{\log N_F(t)}{t}$。

| 版本 | 精确陈述 | 审计判定 |
|---|---|---|
| **强版（错误！）** | 若某求解动力学在 $F$ 上具有正分支熵 $h_F > 0$，则 $F$ 无多项式时间算法。 | **被 4 个反例击穿**：(1) 朴素 DPLL 在 2-SAT 上可呈现正分支熵，但状态合并/蕴含图使其 $O(n)$ 可解；(2) XOR-SAT 在布尔分支树上正熵，但高斯消元 $O(n^3)$；(3) 动态规划（DP）通过备忘录把指数多条轨道合并为多项式个状态；(4) DAG-resolution 通过复用子句把树形指数坍缩为多项式（如 Tseitin 链或特定 pebbling 公式）。 |
| **中版（抗状态合并版本）** | 将 $N_F(t)$ 替换为**不可合并残余子问题等价类数** $N_F^{\mathrm{MN}}(t)$（Myhill–Nerode / 通信复杂度商集大小：两个状态 $s_1, s_2$ 不可合并当且仅当存在未来延续/测试使二者语义结果不同）。则任何无损保持语义的 DAG/备忘录求解器在第 $t$ 层的最小内存状态数 $\ge N_F^{\mathrm{MN}}(t)$（位宽 $\ge \log_2 N_F^{\mathrm{MN}}(t)$）。 | **严格成立**（与 `CircuitEntropy.compression_pigeonhole_barrier` 直接同构），抗 DAG 状态合并与 DP 压缩！但仅给空间/分支程序宽度下界，不直接给一般电路门数下界。 |
| **弱版** | 对**树形无状态合并**求解器（如无学习 DPLL），若每条分支路径上存在持续正分支率（Prover–Delayer 得分 $k$），则搜索树规模 $\ge 2^k$（已由 `ProverDelayer` 证明）。 | 已验证，但仅限树形模型。 |

---

### 猜想 C：对称性破缺深度 $\to$ 求解时间

令 $G_0 = \mathrm{Aut}(F)$，沿求解轨迹的稳定子群降链 $G_0 \ge G_1 \ge \dots \ge G_T$，定义单步对数指标降 $\Delta_t := \log_2 [G_t : G_{t+1}]$ 与总破缺量 $\sum_{t=0}^{T-1} \Delta_t = \log_2 [G_0 : G_T]$。

| 版本 | 精确陈述 | 审计判定 |
|---|---|---|
| **强版（错误！）** | 高对称群 $\log |\mathrm{Aut}(F)| = \Omega(n \log n)$ 蕴含求解时间下界。 | **被 3 个反例击穿**：(1) 空公式 / 全对称 2-SAT 具有 $S_n$ 对称性，但 $O(1)$ 可解；(2) 预处理阶段调用 **canonical labeling / SBP** 一次性打破全部对称性；(3) 代数基底切换（如对对称 XOR-SAT 做高斯消元）在单次选主元中打破大量置换对称性。 |
| **中版（受限等变求解器）** | 限制求解器为**单变量查询的等变顺序模型**（每步最多固定 1 个变量 $v_t$，故 $[G_t : G_{t+1}] = |G_t \cdot v_t| \le n$）：若任何合法解 $\sigma$ 的稳定子群满足 $[G_0 : \mathrm{Stab}_{G_0}(\sigma)] \ge M$（即必须破缺至少 $\log_2 M$ 比特对称性才能唯一锁定一个解），则**仅从对称性破缺本身**就需要至少 $\lceil \log_n M \rceil$ 步（但注意：对 $S_n$ 这仅给出 $\Omega(n)$ 线性步数，**仍是指数不到的线性下界**！）。 | **重要发现**：单靠 $\sum \log [G_t : G_{t+1}]$ 最多给出**线性查询下界** $\Omega(n)$，因为 $[G_0 : 1] \le n! \approx n^n$，除以每步 $\log n$ 只有 $n$！要靠对称性出**指数下界**，必须要求算法是**严格对称保持（不选代表元、被迫探索整条轨道）**，但这等价于禁止任意选点，模型过弱。 |
| **弱版** | 对**禁止任意破缺对称（严格等变批处理）**的搜索或无 SBP 的对称归结，探索单个解的轨道体积 $|G_0 \cdot \sigma|$ 构成冗余遍历下界。 | 仅适用于无 SBP 朴素求解器，无法推广到一般多项式算法。 |

---

### 猜想 D：临界有限尺度标度

对固定公式族 $\{F_{n,\alpha}\}$ 与固定求解动力学 $T_{F,\alpha}$，考察有限尺度标度律 $T(n, \alpha) \approx n^z f((\alpha - \alpha_c) n^{1/\nu})$。

| 版本 | 精确陈述 | 审计判定 |
|---|---|---|
| **强版（不自然/错误）** | 固定求解器在离散 SAT 中普遍出现一维倍周期级联 $\alpha_k$ 与费根鲍姆常数 $\delta \approx 4.669$。 | **否定**：离散 DPLL/CDCL 非自治且无 $C^3$ 二次极大值；重启产生的是**人工周期**；随 $n$ 改变参数产生的是**有限尺度偏移伪标度**；重整化步 $k = 1 \dots \log_2 n$ 是**尺度迭代而非时间周期**。 |
| **中版（经验强但难形式化）** | 在随机 $k$-SAT 的相变窗 $\Delta \alpha \sim n^{-1/\nu}$ 内，平均运行时间、谱隙倒数与归结宽度呈有限尺度标度律；只有当某固定自治连续松弛（如固定 $n$ 下的阻尼 BP 映射）出现真实稳定的最小周期 $2^k$ 吸引子时，才允许定义 $\alpha_k$ 与标度比。 | **科学严谨**：但随机系综的有限尺度标度需要重型概率论，当前 Lean 形式化性价比远低于确定性图论/证明复杂度桥梁。 |
| **弱版** | 用确定性的**扩展率参数 $\alpha = c/q$** 替代随机密度，刻画 `TseitinExpander` 中归结宽度 $W(n, \alpha) = \Omega(\alpha n)$ 与 DAG-resolution 规模下界 $\exp(\Omega(\alpha^2 n))$ 的显式标度关系。 | **完全确定性、已在 Lean 可操作范围内**。 |

---

### 四猜想反例检验矩阵

| 潜在反例 / 攻击机制 | 猜想 A（单基底 Lyapunov） | 猜想 B（朴素分支熵） | 猜想 C（对称性破缺深度） | 猜想 D（倍周期/标度） |
|---|---|---|---|---|
| **2-SAT（蕴含图 / DP）** | CNF 基零膨胀（不反驳，吻合） | **击穿强版**（树分支正熵但 DP 合并为 $O(n^2)$） | **击穿强版**（对称 2-SAT 易解） | 随机 2-SAT $\nu=3$ 标度成立但无倍周期 |
| **XOR-SAT / 高斯消元** | **击穿无基底强版**；证实基底相对弱版 | **击穿强版**（布尔树正熵但高斯消元 $O(n^3)$） | **击穿强版**（单次消元破大量置换对称） | 存在 1-RSB/OGP 但代数算法无临界慢化 |
| **DP 状态合并 / DAG 复用** | 需用累积作用量对接 DAG 归结 | **击穿强版**；迫使改用 Myhill–Nerode 不可合并熵 | 无直接冲突 | 打破树形增长率 |
| **Canonicalization / SBP** | 不影响归结宽度下界（若 SBP 不含隐藏扩展） | 不影响通信商集 | **击穿强版**（预处理一步破缺对称） | 无直接冲突 |
| **CDCL 重启（Luby 序列）** | 不适用 | 制造假循环状态 | 不适用 | **击穿朴素周期检测**（产生人工周期） |

---

## 四、三层桥接定理（严格形式化规范 + 反循环审查）

> **反循环论证审查**：下述三条定理中的动力学/信息参数（消元轨迹宽度/累积生成量、Myhill–Nerode 商集大小、稳定子群指标降）均由**转移算子或语义等价类独立定义**，绝不把“证明规模大”直接塞进前提定义中。

### 第 1 层：受限动力系统定理（基底相对消元轨迹分离定理）
- **对象与量词**：$\forall V, E, \Delta, c, q, k, r, T \in \mathbb{N},\; \forall G : \mathrm{IndexedGraph}\;V\;E,\; \forall \chi : \mathrm{Fin}\;V \to \mathrm{Bool},\; \forall vs : \mathrm{List}\;(\mathrm{Fin}\;E)$
- **假设**：
  1. $0 < E,\; 0 < k \le 2E,\; 0 < c,\; 1 \le T,\; 3T \le V$；
  2. $\forall v, |I_G(v)| \le \Delta$（有界度），`IsEdgeExpander G c q`，`OddTotalCharge χ`（保证不可满足），`vs` 覆盖全部 $E$ 条边；
  3. $q \cdot (\max(\Delta, k) + r + 1) \le c \cdot T$。
- **结论（双基底动力学轨迹直接对照）**：
  1. **$\mathbb{F}_2$-线性基底高斯消元动力学**：每步方程数单调不增 $|\mathrm{xorTrace}(vs, t)| \le V$，累积作用量 $\sum_{t \le E} |\mathrm{xorTrace}(vs, t)| \le (E + 1) V$（零膨胀）；
  2. **CNF 基底 Davis–Putnam 消元动力学**：轨迹上必存在某步达到大宽度 $\max_{t \le E} \mathrm{maxWidth}(\mathrm{cnfTrace}(vs, t)) \ge \max(\Delta, k) + r + 1$，且**累积生成的去重子句总数**满足 $(2E)^r \le (2E - k)^r \cdot \mathcal{A}_{\mathrm{DP}}(vs)$！
- **自然实例接口**：有界度边扩展图上的 Tseitin 公式（如 3-正则 Ramanujan 图）。
- **最小反例（缺任一假设即失效）**：缺 `OddTotalCharge`（$\chi \equiv \mathrm{false}$ 可满足，DP 不会推导出 $\emptyset$）；缺 `0 < c`（不连通图的小奇分量导致低宽度反驳）。

### 第 2 层：证明复杂度桥梁（不可合并轨道 / DP 轨迹 $\to$ width $\to$ general DAG-resolution size）
- **对象与量词**：$\forall n, k, r, w_0 \in \mathbb{N},\; \forall \varphi : \mathrm{CNF}\;n,\; \forall vs : \mathrm{List}\;(\mathrm{Fin}\;n)$
- **假设**：`vs` 覆盖 `Fin n` 且 `¬ Satisfiable φ`。
- **结论（核心桥接引理 `dpTrace_to_dagRefutation`）**：
  沿消元序 `vs` 运行 Davis–Putnam 实空间重整化动力学所生成的全部子句序列 `dpTraceClauses vs φ`，构成一条合法的 **`IsDAGRefutation φ (dpTraceClauses vs φ)`**，且：
  - `dagWidth (dpTraceClauses vs φ) = maxWidthAlongDP vs φ`；
  - `dagSize (dpTraceClauses vs φ) ≤ cumulativeDPAction vs φ`。
  因此，**一般 DAG-resolution 的宽度下界与 BSW 规模下界，直接下界化了任意消元顺序下 DP 动力系统的峰值宽度与累积作用量**！
- **最小反例**：若 `vs` 未覆盖所有变量，可能停在非空不可满足有效公式而未显式生成 `∅`；若 `φ` 可满足，则不存在反驳。

### 第 3 层：一般算法的条件命题（通向 $P \neq NP$ 的精确缺口）
- **精确陈述**：设 $\{F_n\}$ 为一族布尔判定问题（由 $f_n : \mathrm{BoolFn}(n)$ 编码）。若要证明 $f_n \notin \mathrm{SIZE}(\mathrm{poly}(n))$，除上述单基底动力学下界外，**必须额外满足**：
  1. **Representation-Invariance（基底无关性）**：不存在多项式时间基底变换 `BasisTransform CNF B'` 将 $F_n$ 映入某个零膨胀可重整化基底 $B'$（排除 Tseitin $\to \mathbb{F}_2$ 反例）；
  2. **Non-Naturalness（绕开 Razborov–Rudich 壁垒）**：所用动力学不变量不能同时在随机函数上具有大性（`IsLarge`）且多项式可判定（否则由 `ComplexityBarriers.natural_property_hits_prg_barrier` 攻破所有 PRF）；
  3. **Non-Relativization & Non-Algebrization**：必须超越黑盒预言机与低次多项式扩域。
- **诚实声明**：目前没有任何纯动力学/重整化定理满足上述三条，因此**当前框架绝不能直接推出 $P \neq NP$**。

---

## 五、最小可证原型分析、依赖图与排名

### 5.1 为什么选择“DP CNF 消元轨迹 vs 高斯消元 XOR 轨迹”作为第一名最小原型？
1. **真正的动力学转移对照**：不再拿“最终 DAG 证明长度”硬比“方程数”，而是让**同一个消元序 `vs : List (Fin E)`** 分别驱动两个**真正的单步状态转移算子**：
   - `cnfStep v φ := TwoSATPoly.decimateVar v φ`（CNF 基底实空间重整化动力学）
   - `xorStep v sys := XORSATBasis.gaussElimVar v sys`（$\mathbb{F}_2$ 基底高斯消元动力学）
2. **技术可行性核查（诚实确认能否从边扩展性推出 DP 轨迹宽度与累积量增长）**：
   - **可以！而且完全非循环！** 关键桥梁就是上述第 2 层的 **`dpTrace_to_dagRefutation`**：
     - 在去重 `Finset` 版 `decimateVar` 中，每个新生成的归结子句 `p ∪ q` 恰好是一个合法的 `IsResolvent`（前提是保留子句并在 `dpTraceClauses` 中按步追加）！
     - 当 `OddTotalCharge χ` 成立时，由 `G.loopless` 先证 `tseitin_unsat : ¬ Satisfiable (tseitinCNF G χ)`；
     - 由 `decimateAll` 完备性得 `∅ ∈ dpTraceClauses vs (tseitinCNF G χ)`；
     - 从而 `dpTraceClauses vs (tseitinCNF G χ)` 是一条合法 `IsDAGRefutation`！
     - 立刻代入我们**已经 0-`sorry` 证好**的 `TseitinExpander.tseitin_hasBoundaryExpansion` 与 `tseitin_expander_cdcl_lower_bound`，直接导出：
       - **CNF 消元轨迹峰值宽度下界**：`W ≤ maxWidthAlongDP vs (tseitinCNF G χ)`；
       - **CNF 消元轨迹累积生成量下界**：`(2 * E) ^ r ≤ (2 * E - k) ^ r * cumulativeDPAction vs (tseitinCNF G χ)`；
       - **$\mathbb{F}_2$ 消元轨迹零膨胀上界**：`∀ t, (xorTrace vs (tseitinLinSys G χ) t).length ≤ V` 且 `cumulativeXORAction ≤ (E + 1) * V`！
   - **唯一需要注意的工程细节**：`TwoSATPoly.Lit n` 是 `Fin n × Bool`，而 `BSWTradeoff.Lit n` 是 `structure Lit (n : ℕ)`（两者同构但类型不同），因此最干净的做法是在新模块 `Mathmatica/BasisDynamics.lean` 中直接基于 `BSWTradeoff.Clause E` / `BSWTradeoff.CNF E` 写 30 行 `decimateStep : Fin E → CNF E → CNF E`，直接零转换对接 `IsDAGProof`、`TseitinExpander` 与 `BSWDAGFull`！

### 5.2 候选原型依赖图与排名

```mermaid
flowchart TD
    G["TseitinExpander.lean<br/>(IndexedGraph, IsEdgeExpander, tseitinCNF, tseitinLinSys)"]
    XOR["XORSATBasis.lean<br/>(gaussElimVar, 零膨胀 ≤ V)"]
    BSW["BSWDAGFull.lean + ExpanderWidth.lean<br/>(IsDAGRefutation, BSW 规模下界)"]

    DYN["★ 第一名最小原型: BasisDynamics.lean ★<br/>统一 (B, A) 消元动力学骨架 + dpTrace_to_dagRefutation"]
    UNSAT["补证: OddTotalCharge χ + loopless ⇒ ¬ Satisfiable (tseitinCNF G χ)"]
    THM["主桥接定理: 同一消元序 vs 下<br/>XOR 轨迹零膨胀 ≤ V vs CNF DP 轨迹峰值宽度 ≥ W 且累积作用量满足 BSW 下界"]

    G --> DYN
    G --> UNSAT
    XOR --> DYN
    BSW --> DYN
    DYN --> THM
    UNSAT --> THM
```

| 排名 | 最小原型候选 | 数学非平凡性 | 与主线贴合度 | 抗循环/抗反例 | Lean 可行性 | 总评 |
|---|---|---|---|---|---|---|
| **#1** | **基底相对消元动力学（`BasisDynamics.lean`：DP CNF 轨迹 vs $\mathbb{F}_2$ 高斯消元轨迹 + `dpTrace_to_dagRefutation`）** | **5** | **5** | **5** | **5** | **20 / 20（首选）** |
| #2 | 不可合并 Myhill–Nerode 轨道熵 $\to$ 分支程序宽度下界 | 4 | 4 | 4 | 4 | 16 / 20 |
| #3 | 等变单变量查询求解器的稳定子群指标降下界 | 3 | 3 | 3 | 5 | 14 / 20（仅能出线性 $\Omega(n)$ 下界） |
| #4 | 连续阻尼 BP 映射的分岔标度 | 4 | 3 | 2 | 2 | 11 / 20 |

---

## 六、第一名原型的精确 Lean 4 Theorem Signature 草案

```lean
namespace Mathmatica.BasisDynamics

open Mathmatica.BSWTradeoff Mathmatica.DAGResolution Mathmatica.BSWDAGFull
open Mathmatica.ExpanderWidth Mathmatica.XORSATBasis Mathmatica.TseitinExpander

/-- Unified representation basis: syntactic type `Rep n` with Boolean semantics `Models`. -/
structure Basis where
  Rep : ℕ → Type
  Models : ∀ {n : ℕ}, Rep n → (Fin n → Bool) → Prop

/-- A deterministic elimination dynamical system on basis `B` driven by a variable schedule. -/
structure ElimDynamics (B : Basis) (n : ℕ) where
  elimStep : Fin n → B.Rep n → B.Rep n
  size : B.Rep n → ℕ
  width : B.Rep n → ℕ

/-- State at step `t` along elimination schedule `vs`. -/
def elimTrace {B : Basis} {n : ℕ} (D : ElimDynamics B n)
    (vs : List (Fin n)) (F₀ : B.Rep n) : ℕ → B.Rep n := ...

/-- Maximum width observed along the elimination trajectory `0 .. vs.length`. -/
def maxWidthTrace {B : Basis} {n : ℕ} (D : ElimDynamics B n)
    (vs : List (Fin n)) (F₀ : B.Rep n) : ℕ := ...

/-- Cumulative generated constraint action along the trajectory `0 .. vs.length`. -/
def cumulativeAction {B : Basis} {n : ℕ} (D : ElimDynamics B n)
    (vs : List (Fin n)) (F₀ : B.Rep n) : ℕ := ...

/-- Single-variable Davis–Putnam elimination step on `BSWTradeoff.CNF n` (producing exact
`IsResolvent` clauses). -/
def dpStep {n : ℕ} (v : Fin n) (φ : CNF n) : CNF n := ...

/-- **Non-Trivial Bridge Lemma 1 (DP Elimination Trajectory ⟹ General DAG Refutation)**:
If `vs` covers all `n` variables and `φ` is unsatisfiable, then the list of clauses generated
along the DP elimination trajectory `dpTraceClauses vs φ` is a valid `IsDAGRefutation φ`,
whose width is bounded by `maxWidthTrace` and whose size is bounded by `cumulativeAction`. -/
theorem dpTrace_isDAGRefutation {n : ℕ} (φ : CNF n) (vs : List (Fin n))
    (hcov : ∀ v : Fin n, v ∈ vs) (hunsat : ∀ σ : Fin n → Bool, ¬ SatCNF σ φ) :
    IsDAGRefutation φ (dpTraceClauses vs φ) ∧
    dagWidth (dpTraceClauses vs φ) ≤ maxWidthTrace dpDynamics vs φ ∧
    dagSize (dpTraceClauses vs φ) ≤ cumulativeAction dpDynamics vs φ := sorry

/-- **Non-Vacuousness Lemma (Odd Total Charge ⟹ Unsatisfiability of Tseitin CNF)**:
On any loopless graph `G`, an odd number of charged vertices makes `tseitinCNF G χ`
unsatisfiable (removing the vacuous-truth gap from `TseitinExpander`). -/
theorem tseitinCNF_unsat_of_oddCharge {V E : ℕ} (G : IndexedGraph V E) (χ : Fin V → Bool)
    (hOdd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1) :
    ∀ σ : Fin E → Bool, ¬ SatCNF σ (tseitinCNF G χ) := sorry

/-- **Main Comparative Dynamics Theorem (Same Graph, Same Schedule, Two Bases)**:
Under the exact same variable elimination schedule `vs` covering `Fin E` on a bounded-degree
edge expander `(G, χ)` with odd total charge:
1. In the `GF(2)`-linear basis, Gaussian elimination has zero blowup (`size ≤ V` at every step,
   cumulative action `≤ (E + 1) * V`).
2. In the CNF basis, Davis–Putnam elimination MUST reach width `≥ max Δ k + r + 1` and
   incur cumulative generated clause action satisfying `(2 * E) ^ r ≤ (2 * E - k) ^ r * Action`. -/
theorem tseitin_basis_dynamics_separation {V E Δ c_exp q k r T : ℕ}
    (hE : 0 < E) (hk_pos : 0 < k) (hk : k ≤ 2 * E)
    (G : IndexedGraph V E) (χ : Fin V → Bool)
    (hOdd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (hdeg : ∀ v : Fin V, (incidentEdges G v).card ≤ Δ)
    (hexp : IsEdgeExpander G c_exp q) (hc_pos : 0 < c_exp)
    (hT : 1 ≤ T) (hTV : 3 * T ≤ V)
    (hW : q * (max Δ k + r + 1) ≤ c_exp * T)
    (vs : List (Fin E)) (hcov : ∀ e : Fin E, e ∈ vs) :
    (∀ t, (elimTrace xorDynamics vs (tseitinLinSys G χ) t).length ≤ V) ∧
    (max Δ k + r + 1 ≤ maxWidthTrace dpDynamics vs (tseitinCNF G χ)) ∧
    ((2 * E) ^ r ≤ (2 * E - k) ^ r * cumulativeAction dpDynamics vs (tseitinCNF G χ)) := sorry

end Mathmatica.BasisDynamics
```

---

### 下一步执行方案（待你确认）

按你的要求，**尚未写入任何 Lean 文件，也尚未启动任何 SubAgent**。等你审阅本 Research Note 后，若确认启动下一阶段，我将只启动 **2 个并行 SubAgent**：
1. **红队 SubAgent**：专门攻击 `BasisDynamics` 草案中的循环定义风险、基底切换假设、状态合并/去重细节（特别是 `dpStep` 生成子句是否严格满足 `IsResolvent` 而无 tautology/duplicate 漏洞，以及 `tseitinCNF_unsat_of_oddCharge` 在孤立点/平行边上的边界）；
2. **最小原型 SubAgent**：仅实现 `Mathmatica/BasisDynamics.lean` 的最小动力系统骨架 + `dpTrace_isDAGRefutation` + `tseitinCNF_unsat_of_oddCharge` + `tseitin_basis_dynamics_separation`（0 error / 0 warning / 0 `sorry`）。
