# 动力学复杂性 → 算法求解复杂性：桥梁审计与研究设计报告

> **审计原则**：拒绝用物理类比包装已知复杂度定理；严格区分“已验证的抽象条件蕴含”与“自然实例已验证”；对每一个候选参数与定理模板进行反例检验（XOR-SAT/高斯消元、OGP/非稳定算法、CDCL 与一般 DAG 归结的模拟差异、Relativization / Natural Proofs / Algebrization 三大壁垒）。

---

## 一、候选桥梁参数矩阵

评级标准：
- **A**：已有严格数学定理（文献已证或本仓库已形式化）
- **B**：定义清晰、可直接形式化（无本质分析/组合障碍）
- **C**：有大量数值/实验依据，但严格证明缺失或仅限特例
- **D**：目前仅为启发式类比，缺乏可操作定义或存在致命反例

### 1.1 证明与结构宽度类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **归结宽度** $w(\varphi \vdash \bot)$ | 归结反驳中最大子句基数的最小值 | 判定 $\le k$ 为 $n^{O(k)}$，一般为 EXPTIME-完备/难 | 强依赖 CNF 基底；与求解器无关（证明系统固有） | BSW (2001): $S \ge \exp(\Omega((w-w_0)^2/n))$ | 极强：直接归约到 DAG/树形归结规模 | 不撞自然证明（针对受限证明系统，不直接分离电路） | **A** |
| **消元宽度** $\mathrm{ew}(vs, \varphi)$ | 沿变量顺序 $vs$ 执行 `decimateVar` 轨迹的最大子句宽度 | 给定顺序 $vs$ 可模拟；求最优顺序 NP-难 | 依赖 CNF 基底与消元顺序 $vs$ | `RGTreewidth`: $\mathrm{ew} \le w \implies |\varphi_t| \le (2n+1)^w$ | 强：直接给出有界树宽 $P$ 算法上界 | 同上 | **A** |
| **Treewidth / Pathwidth** $\mathrm{tw}(G_\varphi), \mathrm{pw}(G_\varphi)$ | 原始图/关联图树分解最小袋宽 $-1$ | 固定 $k$ 为线性时间（Bodlaender）；一般 NP-难 | 依赖图编码，但跨多数局部 CSP 基底较稳健 | $\mathrm{tw} \le k \implies 2^{O(k)}\mathrm{poly}(n)$ 求解；$\mathrm{pw}$ 控制空间 | 强：Courcelle / 动态规划 / 消元宽度上界 | 无（仅刻画结构参数化复杂度） | **A** |
| **证明 DAG 宽度与规模** $(W_\pi, S_\pi)$ | 给定一般 DAG 归结 $\pi$ 的最大子句长与步数 | 给定 $\pi$ 线性时间可验证 | 依赖 CNF 基底与具体证明 | BSW: $(2n)^r \le (2n-k)^r S_\pi$（`BSWDAGFull`） | 强：p-模拟带重启非确定性 CDCL | 仅针对归结；对扩展弗雷格/电路无效 | **A** |

### 1.2 解空间几何与统计物理相变类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **解空间聚类数** $N_{\mathrm{cl}}(\varphi, r)$ | 解图（边为 $d_H \le r$）的连通分量数 | #P-难 | 基底无关（语义不变量），算法无关 | 聚类数多本身不直接推出难解（如全自由变量或 XOR-SAT） | 弱：需配合势垒或 OGP 才能出下界 | 反例：3-XOR-SAT 指数多孤立解却在 $P$ | **C** |
| **冻结变量比例** $f_{\mathrm{frz}}$ | 在所属团簇内取值恒定的变量占比 | #P-难 / 仅随机系综可分析 | 语义不变量 | 随机 $k$-SAT ($k \ge 8$) 严格存在冻结相（Achlioptas–Ricci-Tersenghi） | 中：可推局部搜索/BP 困难，但推不出一般算法下界 | 反例：XOR-SAT 几乎全冻结却可高斯消元 | **C** |
| **重叠分布** $P(q)$ | 两个均匀随机解的归一化重叠 $\frac{1}{n}\sum \sigma_i \tau_i$ 分布 | #P-难 | 语义不变量 | 1-RSB 中支撑集碎裂为双峰/多峰 | 弱：分布形态需强转为最坏/高概率间隙 | 同上 | **C** |
| **OGP 间隙** $(\nu_1, \nu_2)$ | $\forall \sigma,\tau \in \mathrm{Sol}, d_H(\sigma,\tau) \notin (\nu_1, \nu_2)$（及耦合版 `HasCoupledOGP`） | 判定是否存在 OGP 一般 coNP-难 | 语义不变量；限制对象为 $\delta$-稳定算法 | `OGPBarrier`: $\nu_1+\delta < \nu_2 \implies$ 排除一切 $\delta$-稳定算法 | 强（限稳定/低度多项式/局部算法类） | **撞自然证明**（随机实例高概率成立）+ 拦不住非稳定算法（高斯消元） | **A** |
| **簇间 Hamming 距离** $d_{\mathrm{cl}}$ | 不同团簇间的最小汉明距离 | NP/coNP-难 | 语义不变量 | `OverlapGap`: $2\nu_1 < \nu_2 \implies$ 等价关系与间距 $\ge \nu_2$ | 中：作为 OGP 与 MCMC 混合时间瓶颈的输入 | 同上（不限制非局部代数算法） | **A** |

### 1.3 群论与对称性破缺类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **对称群轨道数** $|\Omega / G_\varphi|$ | 赋值空间在公式自同构群 $G_\varphi \le S_n$ 下的轨道数 | 计算 $G_\varphi$ 等价于图同构（准多项式） | 强依赖语法表示（CNF 列表 vs 语义） | `SATSymmetry`: SBP 保持等可满足性；最小代表元判定 coNP-完备 | 中：SBP 破缺本身可归约自 NP | 对称性破缺本身是语法加速，无法直接分离电路 | **A** |
| **稳定子群链** $G = H_0 \supsetneq H_1 \supsetneq \dots$ | 逐步固定变量或破缺对称后的各向同性子群降链 | 给定生成元可多项式时间计算（Schreier–Sims） | 依赖变量消元顺序 | `EquivariantRG`: 消去不动点保群，非不动点降群 | 弱：目前仅用于剪枝与对称归结下界（如 PHP） | 高对称实例（如全对称 CNF）反而常容易，非单调 | **B** |
| **对称性破缺深度** $d_{\mathrm{SSB}}$ | 将 $G_\varphi$ 破缺至平凡群所需最小变量固定数（群基大小 $\mathrm{base}(G_\varphi)$） | 可多项式近似，精确最小基 NP-难 | 依赖语法自同构群 | 与对称归结/SBP 规模相关 | 弱：不能直接导出运行时间下界 | 反例：$S_n$ 作用的空公式基大小 $n-1$ 但 $O(1)$ 可解 | **B** |
| **轨道体积增长** $|G \cdot \sigma|$ | 单个解的群轨道大小 $[G : \mathrm{Stab}_G(\sigma)]$ | 给定 $G$ 可多项式算 | 依赖语法群 | 轨道越大，对称冗余搜索空间越大（无 SBP 时） | 弱：仅针对不破缺对称的朴素搜索 | 加简单 SBP 即可坍缩，非本质复杂性 | **B** |

### 1.4 信息论与动力学熵类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **轨道熵 / 组合分支熵** $h_{\mathrm{comb}}$ | $\frac{1}{T}\log_2 |\{\mathrm{orbitSig}(x)\}|$ | 需枚举初态（指数） | 依赖求解器转移 $T_\varphi$ 与观测器 `obs` | `CircuitEntropy`: $2^k$ 条可区分轨道 $\implies |\mathrm{Macro}| \ge 2^k$ | 中：直接导出无损状态空间/记忆位宽下界 $b \ge k$ | 针对固定动力学 $T_\varphi$，不能自动跨算法 | **A** |
| **拓扑熵** $h_{\mathrm{top}}(T)$ | Mathlib `DynamicalEntourage` 覆盖熵极限 | 一般不可判定 / 极难计算 | 依赖连续/紧度量空间上的转移 $T$ | 仅对紧空间连续自映射良定义；有限离散空间恒为 0！ | **极弱**：有限状态空间 $T_\varphi$ 的严格拓扑熵恒为 $0$，需取 $n \to \infty$ 归一化 | 直接套用连续定义到有限 $n$ 会退化为 $0$ | **D**（对有限 SAT）；**A**（对连续系统） |
| **Excess Entropy** $E = I(X_{-\infty:0}; X_{0:\infty})$ | 过去与未来观测序列的互信息 | 不可直接由 $\varphi$ 多项式算 | 依赖随机过程/采样策略 | 刻画预测所需最小隐状态信息量（Crutchfield） | 弱：目前在 SAT 求解器上主要是数值统计 | 缺乏从 $E$ 到最坏时间下界的归约 | **C** |
| **粗粒化必留信息位数** $b_{\min}$ | 无损保持测试族语义的最小编码位宽 $\lceil \log_2 |S| \rceil$ | 通信复杂度 / 不可区分等价类计数 | 依赖测试族（等价于单向通信复杂度） | `CircuitEntropy`: `compression_bitwidth_lower_bound` | 强：等价于通信复杂度 / 分支程序宽度下界 | 可过相对化（针对具体通信矩阵），但推电路深度下界需 Karchmer–Wigderson | **A** |

### 1.5 动力系统稳定性与传播类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **收缩率** $K < 1$ | 度量空间上 `ContractingWith K R` | 需解析/谱界定 | 依赖度量与算子 $R$ | `RGUniversality`: 几何收敛 $K^k d(x,y)$（Banach 定理） | 强（用于证明 BP/迭代求解器多项式收敛上界） | 仅能给上界，非收缩不能推出难解 | **A** |
| **谱隙** $\gamma = 1 - \lambda_2$ | 转移矩阵/马尔可夫链（WalkSAT/Glauber）最大非平凡特征值间隙 | 指数维矩阵（无法多项式算） | 强依赖具体随机游走转移核 | 混合时间 $t_{\mathrm{mix}} = \Theta(\gamma^{-1} \log |\Omega|)$ | 强（对 MCMC / Glauber 采样时间给出精确上下界） | 仅限特定马尔可夫链，不限制 CDCL/代数算法 | **A** |
| **Lyapunov 指数** $\lambda_{\max}$ | $\lim_{t\to\infty}\frac{1}{t}\log\|DT^t\|$ | 仅对连续可微松弛（如 CTDS）有定义 | 强依赖连续 ODE/映射松弛（如 Ercsey-Ravasz & Toroczkai CTDS） | 数值上在难解区呈瞬态混沌（transient chaos），逃逸率与难度相关 | 弱：连续时间 $t$ 与离散数字计算步数之间存在精度/步长鸿沟 | 连续模型可隐藏指数精度，不能直接等价于图灵机步数 | **C** |
| **扰动传播速度 / 影响半径** $v_{\mathrm{prop}}$ | 单变量翻转经 $t$ 步传播影响的变量数（Lieb–Robinson 界） | 由因子图最大度 $\Delta$ 给出上界 | 依赖局部更新算子 | 局部算法在 $t$ 轮内仅看半径 $t$ 邻域 | 强（用于证明常数轮局部算法 / 低深 QAOA 下界） | 仅限局部算法，不限全局算法 | **A** |

### 1.6 统计物理临界标度类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **相关长度** $\xi$ | 两点关联函数 $\langle \sigma_i \sigma_j \rangle_c \sim e^{-d(i,j)/\xi}$ 的衰减尺度 | #P-难 | 语义/Gibbs 测度不变量 | $\xi$ 发散标志长程关联，常与 BP 失效、MCMC 慢化伴随 | 弱：无直接到最坏计算时间的归约 | 反例：1D 伊辛链低温 $\xi \to \infty$ 但 $O(n)$ 易解 | **C** |
| **临界慢化时间** $\tau \sim \xi^z$ | 自相关函数衰减时间与动力学临界指数 $z$ | 仅随机系综实验/解析估 | 依赖具体动力学（Glauber/WalkSAT） | 对特定局域动力学有 $\tau \sim L^z$ 标度 | 弱：仅刻画平均情况局域动力学 | 非局域算法（Swendsen–Wang 簇翻转）可直接大幅降低 $z$ | **C** |
| **有限尺度标度指数** $(\nu, \beta, \gamma)$ | 临界窗宽 $\Delta \alpha \sim n^{-1/\nu}$ | 仅随机系综渐近分析 | 依赖随机分布族 | 随机 2-SAT 已严格证明 $\nu = 3$（Bollobás 等）；3-SAT 仅部分界 | 弱：刻画相变窗口宽度，不直接给最坏下界 | 平均情况性质，与最坏 $P \text{ vs } NP$ 有鸿沟 | **A**（2-SAT）/ **C**（3-SAT） |

### 1.7 求解器与算法复杂度类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **求解树大小** $S_{\mathrm{DPLL}}$ | 无学习回溯树叶节点数 | 模拟运行 | 依赖分支启发式 | 精确等价于树形归结规模（`BSWTradeoff` + `ProverDelayer`） | 极强：双向精确等价 | 仅限树形（无学习） | **A** |
| **DPLL / CDCL 运行时间** $T_{\mathrm{CDCL}}$ | 冲突驱动子句学习求解器步数 | 模拟运行 | 强依赖分支策略、学习方案（1-UIP）、重启策略 | 非确定性+任意重启 CDCL **p-模拟一般 DAG 归结**（Pipatsrisawat–Darwiche 2011） | 强：一般 DAG 归结下界 $\implies$ 所有 CDCL 运行时间下界！ | 仅限 CDCL 家族，不覆盖高斯消元/扩展归结 | **A** |
| **学习子句数量 / 重启次数** | CDCL 过程中冲突学习子句总数与重启次数 | 运行时统计 | 强依赖策略与子句删除策略 | 学习子句数 $\le$ 证明 DAG 规模 | 中：受一般 DAG 归结规模下界约束 | 同上 | **B** |
| **空间复杂度** $\mathrm{Space}(\varphi \vdash \bot)$ | 归结证明同时保存在内存中的最大子句数（Clause Space） | 难 | 依赖 CNF 基底 | Atserias–Dalmau (2008): $\mathrm{Space}(\varphi \vdash \bot) \ge w(\varphi \vdash \bot) - w_0$！ | 极强：宽度下界**同时**推出空间下界与时间下界！ | 仅限归结 | **A** |

### 1.8 重整化群谱与普适类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **RG 固定点 / 线性化谱 / 相关方向** | 算子 $\mathcal{R}(g)=g$ 及 $D\mathcal{R}_g$ 的特征值（$|\lambda|>1$ 相关，$|\lambda|<1$ 无关） | 连续函数空间难；离散 CNF 空间无自然线性化导数！ | 极强依赖空间与算子构造 | 连续 1D 动力系统（Lanford / Sullivan / Lyubich）严格成立；**离散 SAT 尚无严格对应线性化谱** | **弱（目前为类比）**：我们仅在抽象标度律（`RGComplexity`）上证了 $\delta^k$ vs $C_0^{2^k}$ | 离散 CNF 空间非 Banach 流形，直接谈 $D\mathcal{R}_g$ 缺乏严格定义 | **A**（连续）/ **D**（离散 SAT） |

### 1.9 基底切换成本类

| 参数 | 精确定义候选 | 规模 $n$ 下可计算性 | 基底/策略依赖 | 已知上下界接口 | 严格归约能力 | 壁垒风险 | 评级 |
|---|---|---|---|---|---|---|---|
| **基底切换成本** $C(\mathcal{B}_1 \to \mathcal{B}_2)$ | 将 $\mathcal{B}_1$ 表示（如 CNF）等价转换为 $\mathcal{B}_2$ 表示（如 $\mathbb{F}_2$ 线性、Horn、多态基）的时间与规模膨胀 | 判定 CNF 是否可重命名 Horn 为线性时间；判定是否等价于 $\mathbb{F}_2$ 线性或寻找隐藏多态基一般困难 | 跨基底核心参数 | `XORSATBasis` 证明一旦处于 $\mathbb{F}_2$ 基则零膨胀；CNF $\to$ $\mathbb{F}_2$ 的局部奇偶子句识别可多项式，但隐藏非线性变换可达到 NP-难 | **极关键**：解释为何“单基底不可重整化”不推出 $P \neq NP$ | **核心反例检验器**：任何跨过基底切换成本的下界都必须直面自然证明壁垒 | **B**（特例）/ **C**（一般基底） |

---

## 二、周期倍增及更一般临界序列的严格审查

### 2.1 离散求解动力系统的严格定义
给定一个 SAT/CSP 公式族 $\{F_n\}$ 与确定性求解算法：
- **状态空间** $S_F$：例如 DPLL/CDCL 的状态 $(\rho, \mathcal{L}, \tau)$（当前部分赋值 $\rho \in \{0,1,\bot\}^n$、学习子句数据库 $\mathcal{L} \subseteq 2^{\mathrm{Lit}_n}$、启发式权重向量 $\tau \in \mathbb{R}_{\ge 0}^{2n}$），或实空间重整化的有效公式空间 $\mathrm{FCNF}(n)$，或连续松弛（如 BP 消息向量 $m \in [0,1]^{2|E|}$）。
- **控制参数** $\lambda$：
  - *问题侧控制参数*：约束密度 $\alpha = m/n$（随机 $k$-SAT）、或连续插值比例 $\lambda \in [0,1]$；
  - *算法侧控制参数*：WalkSAT 噪声参数 $p \in [0,1]$、BP 阻尼因子 $\eta \in (0,1]$、CDCL 衰减因子 $\gamma \in (0,1)$。
- **转移算子** $T_{F,\lambda}: S_F \to S_F$：单步传播/冲突回溯/消息更新/变量抽取。
- **可观测量** $O: S_F \to \mathbb{R}$：当前未满足子句数 $E(\rho)$、冲突率、最大子句宽度 $W(\mathcal{L})$、或消息磁化强度 $M(m)$。

### 2.2 诚实结论：倍周期级联与费根鲍姆常数在离散 SAT 中**不自然**！
逐项检验能否定义 $\lambda_k$、最小周期 $2^k$ 轨道与标度比 $(\lambda_{k-1}-\lambda_{k-2})/(\lambda_k-\lambda_{k-1})$：
1. **对确定性 CDCL / DPLL**：**否定！**
   - CDCL 是**非自治/单调不可逆**的（学习子句集 $\mathcal{L}$ 不断增长或被清理），只要未达固定点或停机，其完整状态 $(\rho, \mathcal{L})$ 在理论上永不重复；如果只投影到 $\rho$ 出现周期，那是求解器陷入死循环（bug）或重启导致的假周期，绝非单峰映射的倍周期级联。
   - 离散布尔状态空间不存在 $C^3$ 二次极大值（$f''(x_0) \neq 0$）和负施瓦茨导数结构，因此没有数学理由产生费根鲍姆常数 $\delta \approx 4.6692016\dots$。
2. **对连续松弛动力学（如带阻尼的 Belief Propagation / 连续时间 SAT 求解器 CTDS）**：**局部可能出现分岔，但仍非普适倍周期！**
   - 在带阻尼 BP 中，调节阻尼 $\eta$ 或密度 $\alpha$ 确实可能在某些特殊因子图上出现周期 2 振荡（类似反铁磁振荡，对应特征值穿过 $-1$ 的翻转分岔），甚至高维 Hopf 分岔或混沌，但因状态空间维度为 $\Theta(n)$（非 1 维单峰），一般不遵循一维费根鲍姆标度比。

### 2.3 非倍周期分岔与算法现象的真实对应
相比倍周期，以下分岔类型在 SAT/CSP 动力学中**真实且常见**：
- **鞍结分岔（Saddle-Node）**：随机 $k$-SAT 在聚类阈值 $\alpha_d$ 处，Survey Propagation / 1-RSB 腔方程突然涌现非平凡解分支——这是最核心的**一阶不连续相变**。
- **叉形分岔（Pitchfork）**：对称伊辛模型或无外场 2-SAT/XOR-SAT 的 $\mathbb{Z}_2$ 自发对称性破缺（我们在 `Renormalization.lean` 已形式化原型）。
- **Hopf 分岔**：连续松弛求解器或无阻尼消息传递在含奇环（frustrated loops）因子图上产生极限环振荡（求解器不收敛）。
- **间歇性（Intermittency）**：难解实例上 CDCL/WalkSAT 呈现长时间停滞（laminar phase）穿插突发冲突雪崩，直接对应算法运行时间的**重尾分布（heavy-tailed runtime）**。
- **危机（Crisis / Boundary Crisis）**：当能量势垒高度被噪声或参数压低时，原本孤立的 OGP 团簇突然合并或吸引盆瞬间坍塌。

### 2.4 四类极易混淆现象的严格区分

| 现象 | 数学本质 | 是否反映真实计算复杂度？ |
|---|---|---|
| **真实求解器周期** | 自治转移 $T_{F,\lambda}$ 在无外部干预下出现最小周期 $p \ge 2$（如无阻尼 BP 在奇环上 2-周期振荡） | 反映该特定算法不收敛，但不等于问题本身 NP-难 |
| **重启产生的人工周期** | Luby 序列或固定间隔 $R_k$ 强制清空部分赋值 $\rho \leftarrow \bot$ | **完全人为**，绝不可当作动力学倍周期！ |
| **问题规模 $n$ 变化造成的伪标度** | 随 $n$ 增大的有限尺度偏移 $\alpha_c(n) - \alpha_c(\infty) \sim n^{-1/\nu}$ | 反映相变窗收敛速率，**不是**固定 $n$ 下的参数分岔级联 |
| **重整化尺度迭代** | 粗粒化算子 $\mathcal{R}: \mathrm{CNF}(n) \to \mathrm{CNF}(n/2)$ 的尺度步 $k = 1, \dots, \log_2 n$ | 反映**有效耦合/宽度随尺度的增长率**，是真正有用的桥梁对象 |

### 2.5 替代费根鲍姆序列的更自然离散临界序列
既然倍周期级联在离散 SAT 中不自然，我们应明确放弃强行寻找 $\delta \approx 4.669$，转而使用以下 **4 个严格可定义、与复杂度直接挂钩的离散序列**：
1. **归结/消元宽度序列** $W(n) = w(F_n \vdash \bot)$：直接通过 BSW 推出时间与空间下界；
2. **簇间汉明距离与 OGP 间隙序列** $(\nu_1(n), \nu_2(n))$：直接通过 `OGPBarrier` 推出稳定算法下界；
3. **局部 Markov 链谱隙序列** $\gamma(n) = 1 - \lambda_2(P_{F_n})$：直接决定局部随机搜索混合时间 $\Theta(\gamma(n)^{-1})$；
4. **有效状态压缩位宽序列** $b_{\min}(n)$：直接通过 `CircuitEntropy` 推出记忆/分支程序宽度下界。

---

## 三、三条桥接定理模板（全量词 + 严格反例审计）

### 模板 A：受限求解器定理（动力学/几何障碍 $\implies$ 稳定算法/局部算法失败）
- **精确陈述**：
  $$\forall n, T, \nu_1, \nu_2, \delta \in \mathbb{N},\; \forall \text{path}: \mathbb{N} \to \mathrm{CNF}(n),\; \forall A: \mathrm{CNF}(n) \to \{0,1\}^n,$$
  $$\Big(\mathrm{HasCoupledOGP}(\text{path}, T, \nu_1, \nu_2) \;\land\; \nu_1 + \delta < \nu_2 \;\land\; \mathrm{IsStableSolver}(A, \text{path}, T, \delta) \;\land\; d_H(A(\text{path}(0)), A(\text{path}(T))) \ge \nu_2\Big)$$
  $$\Longrightarrow\; \exists t \le T,\; \neg\mathrm{Satisfies}(\text{path}(t), A(\text{path}(t))).$$
- **已验证状态**：已在 [OGPBarrier.lean](../../../Mathmatica/OGPBarrier.lean) 中 0-`sorry` 证明。
- **危险反例与过度推广检验**：
  - **反例 1（非稳定代数算法）**：随机 3-XOR-SAT 在临界密度满足 1-RSB 与 OGP，但高斯消元（`XORSATBasis`）对单条方程改动可导致 $O(n)$ 比特翻转（$\delta = n > \nu_2 - \nu_1$，**彻底违反 `IsStableSolver`**），故多项式时间轻松求解。**结论：OGP 绝不能推广为一般 $P \neq NP$ 下界。**
  - **反例 2（平凡端点）**：若端点未被强制分离（如 $A$ 在常数路径上恒输出同一个解），结论不成立，故端点分离假设不可或缺。

### 模板 B：证明复杂度定理（图论边界扩张 $\implies$ 归结宽度 $\implies$ CDCL 指数规模下界）
- **精确陈述**：
  $$\forall n, k, r, w_0, T \in \mathbb{N},\; \forall \varphi \in \mathrm{CNF}(n),\; \forall M: \mathrm{SubadditiveMeasure}(\varphi),$$
  $$\Big(0 < n \;\land\; 0 < k \le 2n \;\land\; (\forall c \in \varphi, |c| \le w_0) \;\land\; 1 \le T < M.\mu(\emptyset) \;\land\; \mathrm{HasBoundaryExpansion}(M, T, \max(w_0, k) + r + 1)\Big)$$
  $$\Longrightarrow\; \forall \pi,\; \mathrm{IsDAGRefutation}(\varphi, \pi) \implies (2n)^r \le (2n - k)^r \cdot |\pi|.$$
- **已验证状态**：抽象条件蕴含已在 [ExpanderWidth.lean](../../../Mathmatica/ExpanderWidth.lean) + [BSWDAGFull.lean](../../../Mathmatica/BSWDAGFull.lean) 中 0-`sorry` 证明。
- **CDCL 模拟关系精确辨析**：
  - **带非确定性分支 + 任意重启的 CDCL** p-模拟一般 DAG 归结（Pipatsrisawat–Darwiche 2011），且任何 CDCL 反驳轨迹均可多项式提取为一般 DAG 归结反驳；因此上述下界**严格构成所有 CDCL 求解器的无条件时间下界**。
  - 反之，**固定启发式/无重启 CDCL** 在某些公式上严格弱于一般 DAG 归结（即一般 DAG 归结有短证明不代表固定配置 CDCL 一定能找到）。
- **基底依赖反例检验（XOR-SAT / Tseitin）**：
  - 扩展图上的 Tseitin 公式本质上是不可满足的 $\mathbb{F}_2$-线性方程组（XOR-SAT）。它在 **CNF 归结基底**下满足上述边界扩张条件，迫使所有 CDCL 求解器耗时 $\exp(\Omega(n))$；但在 **$\mathbb{F}_2$-线性基底**下（`XORSATBasis`），高斯消元零膨胀多项式时间即可反驳！**这严格证明：归结下界只能分离“CNF 归结/CDCL 基底”，不能直接推出 $P \neq NP$。**

### 模板 C：一般电路复杂度的条件定理（从动力学走向 $P \neq NP$ 的精确缺口）
- **精确陈述（条件框架）**：
  $$\forall \text{family } \{f_n : \{0,1\}^n \to \{0,1\}\},\; \forall P_n : \mathrm{BoolFn}(n) \to \mathrm{Prop},$$
  若要证明 $f_n \notin \mathrm{SIZE}(\mathrm{poly}(n))$（从而推出 $P \neq NP$），动力学/结构性质 $P_n$ 必须同时满足：
  1. **有用性（Usefulness）**：$\forall s = \mathrm{poly}(n),\; P_n(f_n) \implies \neg \mathrm{HasCircuitSize}(f_n, s)$（**基底不变性**：对任意布尔门 DAG 成立，而非仅限 CNF 归结或稳定算法）；
  2. **绕开自然证明壁垒（Non-Naturalness）**：在标准密码学假设（存在多项式规模伪随机函数族）下，由 `ComplexityBarriers.natural_property_hits_prg_barrier`，证明手段必须放弃**大性**（即 $P_n$ 仅对极稀疏的结构化函数成立，而非随机实例高概率成立）或放弃**构造性**；
  3. **非相对化与非代数化**：证明不能仅依赖黑盒预言机或低次多项式扩展。
- **为何目前不能直接推出 $P \neq NP$**：
  - 我们的 `OGPBarrier` 违反条件 1（仅限稳定算法，被高斯消元击穿）且违反条件 2（随机实例满足大性）；
  - 我们的 `BSWDAGFull` + `ExpanderWidth` 违反条件 1（仅限 CNF 归结基底，被 $\mathbb{F}_2$ 基底与扩展弗雷格击穿）；
  - 我们的 `CircuitEntropy` 仅限制固定动力系统的状态编码位宽（通信/空间下界），尚未转化为无限制深度 DAG 电路的门数下界。

---

## 四、8 个已有 Lean 4 模块的逐个严苛审计与依赖图

### 4.1 逐模块诚实审计表

| 模块 | 实际证明了什么？ | 是否已有自然实例验证？ | 关键断链 / 严禁夸大的点 |
|---|---|---|---|
| `RGUniversality.lean` | **抽象条件蕴含**：把 Mathlib `ContractingWith` 包装成 `ContractingRGFlow`，证几何收敛与连续观测量极限一致 | **无**（未对任何具体重整化算子或 SAT 实例构造 `ContractingWith`） | **与离散 SAT 零代码依赖**！绝不能声称已把费根鲍姆普适性连到 SAT |
| `PeriodDoubling.lean` | **具体连续实例已验证**：逻辑斯蒂映射 $f_\mu(x)=\mu x(1-x)$ 在 $\mu=3$ 失稳且 $\mu>3$ 诞生 `minimalPeriod = 2` 轨道 | **有（连续 1D 映射）**，但仅 1 个经典映射 | **与离散 SAT/复杂度零代码依赖**；未证 $\mu_2, \mu_3, \dots$ 级联或费根鲍姆常数 |
| `DynamicalComplexity.lean` | **汇总封装**：把 `TwoSATPoly`（Phase I）、`OGPBarrier`+`isingChainCNF`（Phase II）、`BSWTradeoff`（Phase III）与抽象 `feigenbaum_log_depth_poly` 打包到一个结构中 | **有玩具/特例实例**（2-SAT、伊辛链）；Phase III 仅接了抽象条件，**未接具体自然难例** | `ThreePhaseSummary` 是三个独立定理的**合取打包**，并非从同一动力学算子自动推出三相转化 |
| `CircuitEntropy.lean` | **抽象条件蕴含**：鸽巢原理推出“$2^k$ 条可区分观测轨道 $\implies |\mathrm{Macro}| \ge 2^k$” | **无**（未对任何具体求解器/SAT 族证明存在 $2^k$ 条可区分轨道） | 仅刻画固定动力学的记忆压缩位宽，**不是**布尔电路门数下界 |
| `RGTreewidth.lean` | **抽象条件蕴含 + 自然特例**：有界消除宽度 `HasElimWidthBounded w vs φ` $\implies$ 全轨迹 $|\varphi_t| \le (2n+1)^w$；已实例化 2-SAT ($w=2$) | **有（2-SAT）**；尚无一般有界树宽图（如 1D 链上 3-SAT）的显式构造 | 未证明“输入图 treewidth $\le w \implies$ 存在消除顺序使 `HasElimWidthBounded w`” |
| `BSWDAGFull.lean` | **核心一般定理（非平凡！）**：完整证明 BSW (2001) 一般 DAG 归结宽度-规模权衡 `bsw_dag_size_lower_bound` | **无**（纯通用证明复杂度定理，本身独立成立且价值极高） | 需下游提供具体自然公式族的宽度下界才能产出无条件指数下界 |
| `ExpanderWidth.lean` | **抽象条件蕴含**：`SubadditiveMeasure` + `HasBoundaryExpansion` $\implies$ `dagWidth ≥ W` $\implies$ CDCL 规模下界 | **无！最大断链所在**：尚未对任何具体公式族（如 Tseitin / 扩展图 3-CNF）构造 `SubadditiveMeasure` 并证明 `HasBoundaryExpansion` | 在补上自然公式族实例前，尚不能宣称已机器证明某个自然族的 CDCL 指数下界 |
| `XORSATBasis.lean` | **完整机制已验证**：$\mathbb{F}_2$ 线性高斯消元零膨胀 + 等可满足性（对任意 `LinSys n` 成立） | **有（任意 $\mathbb{F}_2$ 线性系统）** | 尚未与 `BSWTradeoff.CNF` 建立“同一 Tseitin 图公式的 CNF 编码 vs $\mathbb{F}_2$ 编码”的显式对照定理 |

### 4.2 真实代码依赖图（按 5 类状态标注）

```mermaid
flowchart TD
    %% 图例节点状态：
    %% [已验证定义] / [已验证但条件化定理] / [自然实例已验证] / [经验猜想] / [关键未证明桥梁]

    subgraph 连续动力学分支["连续动力学分支（目前与离散分支零代码依赖！）"]
        PD["PeriodDoubling.lean<br/>[自然实例已验证: 逻辑斯蒂 μ=3]"]
        RGU["RGUniversality.lean<br/>[已验证但条件化定理: ContractingWith]"]
        SCH["Schwarzian.lean<br/>[自然实例已验证: Mathlib PR #46493]"]
        FEIG["费根鲍姆不动点存在性与 δ=4.669<br/>[关键未证明桥梁 / 仅连续理论]"]
        SCH -.-> FEIG
        RGU -.-> FEIG
        PD -.-> FEIG
    end

    subgraph 离散上界分支["离散可重整化上界分支 (P)"]
        TWO["TwoSATPoly.lean<br/>[自然实例已验证: 2-SAT ≤ (2n+1)²]"]
        RGTW["RGTreewidth.lean<br/>[已验证但条件化定理: ew ≤ w ⇒ (2n+1)^w]"]
        XOR["XORSATBasis.lean<br/>[自然实例已验证: F₂ 高斯消元零膨胀]"]
        TWO --> RGTW
    end

    subgraph OGP障碍分支["解空间几何与稳定算法障碍分支"]
        OGP["OverlapGap.lean<br/>[已验证但条件化定理: OGP ⇒ 团簇等价]"]
        OGPB["OGPBarrier.lean<br/>[已验证但条件化定理: 排除 δ-稳定求解器]"]
        EXPB["ExplicitBarriers.lean<br/>[自然实例已验证: 铁磁伊辛链 OGP / PHP 不可满足]"]
        OGP --> OGPB
        OGPB --> EXPB
    end

    subgraph 证明复杂度下界分支["证明复杂度 / CDCL 指数下界分支"]
        BSWT["BSWTradeoff.lean<br/>[已验证但条件化定理: 树形 BSW]"]
        DAG["DAGResolution.lean<br/>[已验证但条件化定理: BSW Lemma 3.5]"]
        BSWD["BSWDAGFull.lean<br/>[已验证但条件化定理: 一般 DAG/CDCL BSW]"]
        EXPW["ExpanderWidth.lean<br/>[已验证但条件化定理: 次可加度量 ⇒ CDCL 下界]"]
        BSWT --> DAG --> BSWD --> EXPW
    end

    subgraph 汇总与壁垒检验["汇总与壁垒层"]
        DC["DynamicalComplexity.lean<br/>[已验证但条件化定理: 三相合取打包]"]
        CE["CircuitEntropy.lean<br/>[已验证但条件化定理: 轨道熵 ⇒ 宏状态下界]"]
        CB["ComplexityBarriers.lean<br/>[已验证定义 + 条件化定理: 电路 & 自然证明壁垒]"]
        TWO --> DC
        EXPB --> DC
        BSWT --> DC
        DC --> CE
    end

    %% 关键未证明桥梁（下一阶段核心目标）
    BRIDGE1["★ 关键未证明桥梁 #1 ★<br/>Tseitin 扩展图公式族:<br/>图边扩张 ⇒ SubadditiveMeasure + HasBoundaryExpansion<br/>⇒ CDCL 指数下界 vs F₂ 多项式上界"]
    BRIDGE2["关键未证明桥梁 #2<br/>一般图 treewidth ≤ w ⇒ 存在消元序 HasElimWidthBounded"]
    BRIDGE3["经验猜想 / 开放难题<br/>基底不变的一般布尔电路下界 (P ≠ NP)"]

    EXPW -.-> BRIDGE1
    XOR -.-> BRIDGE1
    RGTW -.-> BRIDGE2
    BRIDGE1 -.-> BRIDGE3
    CB -.-> BRIDGE3
```

---

## 五、候选桥梁多维评分与第一名选型

### 5.1 五维评分表（每项 1–5 分，满分 25 分）

| 候选桥梁 | 数学非平凡性 | $P \text{ vs } NP$ 相关度 | Lean 可行性 | 已有自然实例 | 绕开反例能力 | 总分 |
|---|---|---|---|---|---|---|
| **#1：Tseitin 扩展图公式族 $\to$ 次可加度量/边界扩张 $\to$ `BSWDAGFull` CDCL 指数下界 + `XORSATBasis` $\mathbb{F}_2$ 基底对比** | **5** | **4** | **5** | **5**（显式图公式） | **5**（主动刻画基底依赖，零过度推广） | **24 / 25** |
| **#2：图论 Treewidth $\le w$ $\to$ 存在消元序 `HasElimWidthBounded w` $\to$ `RGTreewidth` 多项式上界** | 4 | 3 | 4 | 4（1D 链/树上 3-SAT） | 5 | **20 / 25** |
| **#3：归结宽度 $\to$ Atserias–Dalmau 子句空间下界（`Space ≥ W - w₀`）** | 4 | 3 | 4 | 3（需接 Tseitin/PHP） | 4 | **18 / 25** |
| **#4：随机 $k$-SAT 1-RSB / OGP 概率存在性证明** | 5 | 3 | 2（需大量概率/一阶二阶矩） | 3 | 2（撞自然证明 + 仅限稳定算法） | **15 / 25** |
| **#5：强行在离散求解器中寻找费根鲍姆常数 $\delta$** | 2 | 1 | 1 | 1 | 1（被非自治/离散性证伪） | **6 / 25** |

---

### 5.2 第一名桥梁选型与精确设计

**第一名桥梁**：**「显式 Tseitin 图公式族 $\to$ 奇偶性边界扩张（构造 `SubadditiveMeasure` + 证明 `HasBoundaryExpansion`）$\to$ 接入 `ExpanderWidth` & `BSWDAGFull` 推出无条件一般 DAG/CDCL 指数下界，同时在 `XORSATBasis` 下给出同一公式族的 $\mathbb{F}_2$ 零膨胀多项式上界」**。

#### 为什么它是最佳端到端突破口？
1. **彻底补上审计发现的最大断链**：把 `BSWDAGFull` + `ExpanderWidth` 从“抽象条件蕴含”真正升级为**“自然显式公式族的无条件 CDCL 指数下界”**！
2. **一箭双雕验证基底依赖（猜想 I'）**：对**同一个**图 $G$ 与奇数电荷函数 $\chi$，证明其在 CNF 归结基底下触发指数下界，而在 $\mathbb{F}_2$ 线性基底（`XORSATBasis`）下零膨胀多项式可反驳。
3. **纯组合、100% Lean 4 可行**：只需图连通性、边割扩展常数（Cheeger 边扩张 `IsEdgeExpander G c`）与有限集奇偶求和，不依赖重型概率论。

#### 红队预审计（最危险的潜在反例 / 隐藏假设）
在写证明前必须主动设防的 5 个坑：
1. **电荷总和奇偶性**：若 $\bigoplus_{v \in V} \chi(v) = \mathrm{false}$（偶数个奇顶点），Tseitin 公式是**可满足的**，不存在反驳！必须假设 `oddCharge : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1`。
2. **图连通性**：若 $G$ 不连通且某个小连通分量本身就有奇数总电荷，则反驳只需在该小分量内完成，宽度下界只由小分量决定，不随全图规模 $n$ 增长！必须假设连通性（实际上边扩张条件 `IsEdgeExpander G c`（对所有 $|U| \le |V|/2$ 有 $|\partial U| \ge c |U|$ 且 $c > 0$）**自动蕴含连通性**！）。
3. **最大度 $d$ 有界性**：Tseitin 公式将每个顶点 $v$ 的奇偶约束编码为 $2^{\deg(v)-1}$ 条宽度为 $\deg(v)$ 的 CNF 子句。若顶点度无界，则初始宽度 $w_0 = \Delta(G)$ 太大，BSW 中的 $\max(w_0, k) + r$ 会失效！必须假设有界度 $\forall v, \deg(v) \le \Delta$（如 3-正则扩展图 $\Delta = 3$）。
4. **单边多变量编码细节**：每条无向边 $e \in E$ 对应 1 个布尔变量（不是每条有向边 1 个变量），边数 $n = |E| \le \frac{\Delta}{2} |V|$，需避免自环和重边。
5. **度量定义精确性**：`μ(c)` 必须定义为**“存在一个大小 $\le m$ 的顶点子集 $U \subseteq V$，使得 $U$ 上所有顶点公理合取逻辑蕴含子句 $c$（semantic entailment）”**的最小 $m$！
   - 当 $c$ 属于顶点 $v$ 的公理时，取 $U = \{v\} \implies \mu(c) \le 1$；
   - 弱化保持蕴含 $\implies \mu(c_2) \le \mu(c_1)$；
   - 归结由 $U_1 \cup U_2$ 蕴含 $\implies \mu(c) \le |U_1 \cup U_2| \le \mu(c_1) + \mu(c_2)$；
   - 空子句 $\emptyset$ 蕴含不可满足，而连通图中任何真子集 $U \subsetneq V$ 的 Tseitin 约束都是**可满足的**（只需把多余的奇偶性沿生成树推到 $V \setminus U$ 中的一个顶点即可！），故 $\mu(\emptyset) = |V|$！
   - 对任意处于中间带 $|V|/3 < \mu(c) \le 2|V|/3$ 的子句 $c$，取极小覆盖集 $U$（$|U| = \mu(c)$），若 $c$ 漏掉了边界 $\partial U$ 中的某条边 $e$，则可构造满足 $U$ 却伪造 $c$ 的赋值（只需在 $U$ 内满足、在 $\partial U$ 上按伪造 $c$ 赋值、再调整未在 $c$ 中出现的边 $e$ 的奇偶性）$\implies$ 实际上对每个 $c$，若 $\partial U$ 中**所有**边都未被 $c$ 覆盖是不可能的；更精确地说，对极小覆盖 $U$，每个与 $U$ 相邻的连通分支至多留 1 条自由边即可吸收奇偶性，从而精确得到 **$|\partial U|$ 与 $|c|$ 的定量关系**（这是红队必须严查的核心引理！）。

---

### 5.3 第一名桥梁的 Lean 4 Theorem Signature 草案

```lean
namespace Mathmatica.TseitinExpander

open Mathmatica.BSWTradeoff Mathmatica.DAGResolution Mathmatica.BSWDAGFull
open Mathmatica.ExpanderWidth

/-- A finite simple graph on vertex set `Fin V` with edge set indexed by `Fin E`. -/
structure IndexedGraph (V E : ℕ) where
  endpoints : Fin E → Fin V × Fin V
  loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2

/-- The edge boundary `∂ U` of a vertex subset `U ⊆ Fin V`: edges with exactly one endpoint in `U`. -/
def edgeBoundary {V E : ℕ} (G : IndexedGraph V E) (U : Finset (Fin V)) : Finset (Fin E) :=
  Finset.univ.filter (fun e =>
    ((G.endpoints e).1 ∈ U ∧ (G.endpoints e).2 ∉ U) ∨
    ((G.endpoints e).2 ∈ U ∧ (G.endpoints e).1 ∉ U))

/-- Edge expansion: every subset `U` of size at most `V / 2` has boundary at least `c` times `|U|`
(stated in exact integer arithmetic with denominator `q > 0`: `c * U.card ≤ q * (edgeBoundary G U).card`). -/
def IsEdgeExpander {V E : ℕ} (G : IndexedGraph V E) (c q : ℕ) : Prop :=
  0 < q ∧ ∀ U : Finset (Fin V), 2 * U.card ≤ V → c * U.card ≤ q * (edgeBoundary G U).card

/-- The CNF encoding of the Tseitin formula on graph `G` with vertex charge `χ : Fin V → Bool`. -/
def tseitinCNF {V E : ℕ} (G : IndexedGraph V E) (χ : Fin V → Bool) : CNF E := sorry

/-- **Core Lemma 1 (Subadditive Semantic Measure)**:
`tseitinMeasure G χ` is a valid `SubadditiveMeasure (tseitinCNF G χ)` with `μ ∅ = V`
whenever `G` is connected and `χ` has odd total charge. -/
def tseitinMeasure {V E : ℕ} (G : IndexedGraph V E) (χ : Fin V → Bool) :
    SubadditiveMeasure (tseitinCNF G χ) := sorry

theorem tseitinMeasure_empty_eq {V E : ℕ} (G : IndexedGraph V E) (χ : Fin V → Bool)
    (hConn : IsConnected G) (hOdd : OddTotalCharge χ) :
    (tseitinMeasure G χ).μ ∅ = V := sorry

/-- **Core Lemma 2 (Edge Expansion ⟹ Boundary Expansion of `tseitinMeasure`)**:
If `G` is an edge expander, every intermediate-measure clause has width at least `W`. -/
theorem tseitin_hasBoundaryExpansion {V E c q T W : ℕ}
    (G : IndexedGraph V E) (χ : Fin V → Bool)
    (hExp : IsEdgeExpander G c q) (hOdd : OddTotalCharge χ)
    (hW : ... ) :
    HasBoundaryExpansion (tseitinMeasure G χ) T W := sorry

/-- **Flagship End-to-End Theorem (Tseitin Expander ⟹ Exponential CDCL / DAG Resolution Lower Bound)**:
Plugging Lemma 1 & Lemma 2 directly into `ExpanderWidth.boundary_expansion_dag_size_lower_bound`. -/
theorem tseitin_expander_cdcl_lower_bound {V E Δ c q T k r : ℕ}
    (G : IndexedGraph V E) (χ : Fin V → Bool)
    (hE : 0 < E) (hk : 0 < k) (hkn : k ≤ 2 * E)
    (hDeg : MaxDegreeLe G Δ) (hExp : IsEdgeExpander G c q) (hOdd : OddTotalCharge χ)
    (hBand : ... ) :
    ∀ π : List (Clause E), IsDAGRefutation (tseitinCNF G χ) π →
      (2 * E) ^ r ≤ (2 * E - k) ^ r * dagSize π := sorry

/-- **Basis-Dependence Companion Theorem**:
The exact same Tseitin instance `(G, χ)`, when represented in the `𝔽₂`-linear basis
(`Mathmatica.XORSATBasis`), is monotonically reduced with zero blowup (`≤ V` equations). -/
theorem tseitin_f2_zero_blowup {V E : ℕ} (G : IndexedGraph V E) (χ : Fin V → Bool)
    (vs : List (Fin E)) :
    (XORSATBasis.gaussElimList vs (tseitinLinSys G χ)).length ≤ V := sorry

end Mathmatica.TseitinExpander
```

---

### 下一步执行方案（待你确认）

按你的要求，**尚未启动任何 SubAgent**。等你审阅本报告后，如果你认可这个第一名桥梁选型，我将只启动 **2 个并行 SubAgent**：
1. **SubAgent 1（红队审稿人）**：专门攻击 `tseitin_hasBoundaryExpansion` 中“极小覆盖集 $U$ 的边界 $\partial U$ 与子句宽度 $|c|$ 之间的精确关系”（找出最小反例、检验是否需要 `c` 与 `∂U` 的精确分量计数而非朴素 1-边论证，并给出无懈可击的精确引理假设）；
2. **SubAgent 2（形式化原型工程师）**：基于 `ExpanderWidth` + `XORSATBasis` 在 `Mathmatica/TseitinExpander.lean` 中构建 `IndexedGraph`、`tseitinCNF`、`tseitinLinSys`、`tseitin_f2_zero_blowup` 以及 `tseitinMeasure` 的可编译 Lean 4 原型。
