# 二值元胞、倍周期和控制

先在浏览器打开 index.html。前三个模型分别用于倍周期、二值扩散、相位选择，不共享临界参数。

## 密度与空间排列

每个格点独立有放回地从全体抽取 12 点，活数 j，独立按 r j(12−j)/132 激活。TotalisticCascade.lean 在 0 ≤ r ≤ 11/3 证明概率合法，并给出二项加权恒等式。给定当前密度 x，下一步活数为 Bin(N, f(x))，其中 f(x)=rx(1−x)。条件标准差至多 1/(2√N)（密度单位）。由 f 的 Lipschitz 常数 r，初始密度一致时，第 t 步相对确定轨道的期望绝对误差至多 (1+r+…+r^(t−1))/(2√N)。这只给出固定时间极限。有限 N 时零态吸收，每一步全灭概率至少 (1−r/4)^N，因此无限时几乎必然全灭。

改为连续 12 格滑窗。记 q_i 为局域活比例，环上均值 x，方差 V。逐项平均 q_i(1−q_i) 就给出下一步条件期望 12r[x(1−x)−V]/11。local.py 用有理数检验两种排列的所有平移。即使 x 相同，V 也随排列改变。该公式没有证明更高阶统计量闭合。

cascade.py 求 f^p(1/2)=1/2，crossings.py 联立 f^p(y)=y 和 (f^p)'(y)=−1，p 为 2 的幂。两列按各自参数序列计算前一区间长度除以本区间长度。根由高精度浮点迭代求得，未做区间验证。finite.csv 的 separated_fraction 是从 1/2 出发，经过 p/2 步与确定轨道的距离小于确定轨道偏离 1/2 幅度的一半的比例，每组 1024 次。

## 局域干预

Rule90Control.lean 在每轮更新后允许对两个固定格独立异或。SeedUnion.lean 采用更新前置活，随机门固定。由并集定理，给定门序列和允许的时空点集，预算 k 的终态恰是至多 k 个单种子后代集之并。要精确得到目标，先剔除会产生目标外活格的种子，再检查余下后代集能否在预算内覆盖目标。该判据使用完整门序列，不提供预知未来的在线策略，也没有证明一般的计算困难性。

spreading.cpp 用共用随机门比较策略，初始为空，t=0 至 255，x'ᵢ=ηᵢ(xᵢ OR xᵢ₋₁)。feedback 在首次灭绝后补种一次。repeat 在第 128 步原地再置活，不论该格是否已活。参考组全活开始。
flip.cpp 为连续变量对照，z=x−(1−1/r)，先更新 (2−r)z−rz²，再按左右各 1/4、本格 1/2 扩散。仅初态有高斯扰动，每个干预格加 10⁻⁶。sigma=0 仅一次确定轨道。两种相位均要求截止时刻及其前 31 步全环符合严格符号和幅度判据。

## 重跑

Python 3 需要 mpmath 和 numpy。C++ 使用支持 unsigned __int128 的 GNU 环境。标准库正态采样可能因平台不同而变化。Lean 文件对应 asymmachine/newMath PR 16。

    python3 cascade.py && python3 crossings.py && python3 local.py
    g++ -O3 -std=c++17 spreading.cpp -o spreading && ./spreading > spreading.csv
    g++ -O3 -std=c++17 flip.cpp -o flip && ./flip > flip.csv
    python3 dashboard.py

参考文献
- [Bagnoli 2026](https://link.springer.com/article/10.1140/epjs/s11734-026-02271-5)
- [Feigenbaum](https://people.math.harvard.edu/archive/118r_spring_05/handouts/feigenbaum.pdf)
- [Directed percolation](https://arxiv.org/pdf/cond-mat/9707098)

## 首次分叉附近的线性机制

连续格点模型在均匀不动点的雅可比是 (2−r) 乘以扩散算子。代入环上第 k 个傅里叶模式，乘子为 (2−r)cos²(πk/N)。所以 3 < r < 3+tan²(π/N) 时，只有均匀模式线性失稳，窗口宽度约为 π²/N²。该结论只描述无穷小扰动，不保证最终选相。128 格的窗口上沿约 3.000603，r=3.01 的实验已超出该窗口。

对单格幅度 ε 的正脉冲，线性化后第 t 步均值为 ε(2−r)^t/N。负乘子解释相同干预相差一步会反转相位。在独立初态标准差 σ 下，均值初始信噪比为 ε/(σ√N)。N=128、ε=10⁻⁶ 时，σ 从 10⁻⁸ 升至 10⁻⁶，信噪比从约 8.84 降至 0.0884。多个正脉冲的均值只取决于总幅度，其傅里叶分布则取决于位置。四等距脉冲恰好抵消 k 不是 4 的倍数的模式。

scale.py 用独立 NumPy 随机种子重做 r=3.01、初态标准差 10⁻⁸、截止 2048 步的环长扫描。每个环长的六组共用 96 个初态。Quarter 表示四点各加 2.5×10⁻⁷，与单点总幅度一致。先运行 python3 scale.py 再运行 dashboard.py。
