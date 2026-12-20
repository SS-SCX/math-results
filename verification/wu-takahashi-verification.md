# Wu–Takahashi 单步酉扩张：逐项核对

- 底稿：12 月 18 日可编辑稿，保留 Shan Chenxi、City University of Hong Kong 和原作者贡献、AI 披露。引言说明为什么双边尾部的缺陷量既控制有限周期构造，也能留下双边移位成分。
- 原题取 Wu–Takahashi 的单步压缩 \(T=J^*UJ\)，不是所有幂次同时压缩。Lean 主声明 WuTakahashi.WuTakahashi_question51_counterexample 检查具体反例。复权重的双尾判据及候选的有限周期扩张由 WuTakahashi.complex_oneStep_finite_cycle_iff_both_nonsummable 检查；WuTakahashi.complex_purePoint_one_step_forces_nonsummable_tails 给出纯点必要条件。
- [原日志](https://github.com/SS-SCX/math-results/blob/main/verification/wu-takahashi.log)包含 16 个项目模块的干净构建。补存的[复权重三模块日志](https://github.com/SS-SCX/math-results/blob/main/verification/wu-takahashi-complex.log)是另外一次历史检查；这三份源码逐文件比对，与[公开包](https://github.com/SS-SCX/math-results/blob/main/wu-takahashi.zip)字节一致。没有把两份日志写成一次 19 模块全新复跑。列出的声明只用标准公理。本轮只重新编译 PDF。
- 谱解释、所有幂次的阻碍及另一段迹类扰动论证不在这几条 Lean 结论中。
