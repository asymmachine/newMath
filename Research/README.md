# 动力系统、信息容量与控制

[总问题](https://github.com/asymmachine/newMath/issues/19) · [Lean 定理](../Mathmatica)

| 资料 | 如何使用 | 证据范围 |
|---|---|---|
| [线性耦合](Linear/LinearRank-notes.md) · [残余计数](Linear/report.md) | 在 Linear 运行 python3 check.py、verify.py 和 witness.py | 纸笔推导、有限枚举和 11 个搜索样本。search.py 持续搜索，手动停止 |
| [元胞控制](PatternLab/README.md) | 下载后打开 PatternLab/index.html | Life 特定轨迹、Rule 90 和同步试验 |
| [倍周期与干预](PatternLab/Bifurcation/README.md) | 下载后打开 PatternLab/Bifurcation/index.html | 条件期望恒等式已证。极限常数、扩散概率与选相率为数值研究 |
| [元胞自动机局部最终满射](CellularAutomata/LEO/README.md) | 在 CellularAutomata/LEO 运行 python3 verify.py | 三条 2 对 1 规则的计算机辅助证明，由 Claude 写成并用第二套代码复核，未经人类专家审查，未做 Lean 验证 |

Linear 中每个 witness 文件包含随机种子、二元矩阵的列编码及五项结果，依次为最小峰宽、最小总状态数、限制在最小峰宽时的最小总状态数、两个目标各自的变量顺序。种子 377 的完整枚举给出 3、24、25。静态状态数不能直接当作算法时间。

时间分块、传播锥、边界容量与换基见 Mathmatica 中的 Lean 模块。脚本的原始参数和随机种子保留在对应源文件中。实验数据用于复核指定模型，跨模型推广见下列问题。

## 研究问题
- [20 · 费根鲍姆常数｜有限局域元胞在何种混合尺度下保留倍周期级联？](https://github.com/asymmachine/newMath/issues/20)
- [21 · 空间粗粒化｜密度与局域方差能否闭合两步演化？](https://github.com/asymmachine/newMath/issues/21)
- [22 · 临界控制｜固定总脉冲下最小控制点数如何随环长增长？](https://github.com/asymmachine/newMath/issues/22)
- [23 · Rule 90｜任意控制点集合何时能在有限轮内控制指定区域？](https://github.com/asymmachine/newMath/issues/23)
- [24 · 非线性 Pattern｜知道未来与仅观察当前状态时，最少需要几次补子？](https://github.com/asymmachine/newMath/issues/24)
- [25 · 线性耦合｜跨尺度秩、换基成本与在线残余状态数如何关联？](https://github.com/asymmachine/newMath/issues/25)
- [26 · 重整化与张量几何｜保持局域性的模拟何时产生真实算法加速？](https://github.com/asymmachine/newMath/issues/26)
