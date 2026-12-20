# Schneider–Petty 三维稿：逐项核对

- **稿件与署名：**以 12 月 18 日含 Lean 小节的新版可编辑稿为底稿，而不是 GitHub 之前仍写着 “Working manuscript” 的旧 PDF。署名 Shan Chenxi，单位 City University of Hong Kong。此前稿件的作者贡献及 AI 披露原样保留，未新增未经核实的个人贡献。
- **主定理：**对 `m ≥ 2` 和有非空内部的任意三维凸体，`Schneider.schneider3_verified` 直接验证正规化高阶差体的锐下界及“等号当且仅当是椭球”。不要求中心对称，也不声称高维结论。
- **投影体：**`Schneider.petty3_verified` 直接验证三维非极性投影体的锐下界及椭球等号情形。这是 Chen、Feng、Li、Xi、Xu 已给出的几何定理，不把它列为本文的历史首创。本文文字证明以它为输入，解释三重平移系数如何进入高阶差体下界；Lean 中对应投影体结论不是额外公理。
- **范围边界：**两个终端定理不等于逐行验证正文。Janson 的随机旋转比较、固定凸体覆盖常数，以及文末平面解释不是上述两条终端声明。
- **现有日志：**Lean 4.19.0、Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。完整源码日志记录 116 个项目模块从干净项目构建（使用固定的已构建 Mathlib 依赖）。独立的另一份记录重建最后 16 个装配模块，使用固定的基础模块对象。两份终端公理审核均仅列 `propext`、`Classical.choice`、`Quot.sound`。本轮没有重跑 Lean；重编并逐页检查了五页 A4 PDF。
- **公开资料：**[Lean 源码包](https://github.com/SS-SCX/math-results/blob/main/schneider-petty-3d.zip)；[116 模块日志](https://github.com/SS-SCX/math-results/blob/main/verification/schneider-petty-3d-source-only.log)；[最后 16 模块的独立复跑](https://github.com/SS-SCX/math-results/blob/main/verification/schneider-petty-3d.log)。
