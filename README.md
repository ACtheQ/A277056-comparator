# Comparator for OEIS A277056

[Paper, Theorem 1](https://projectdiderot.com/papers/87b59505-017e-4409-ad31-a10ff60dd0c4) · [Original formalization](https://github.com/ACtheQ/A277056) · [Verification runs](https://github.com/ACtheQ/A277056-comparator/actions)

Review Challenge.lean first. The intentional sorry is only a placeholder for the target proposition. Solution.lean is self-contained and has no sorry. It ports the original proof to Lean 4.37.1, removing redundant dsimp steps and exposing the threshold in upperAt. Only Std is imported.

On Linux with elan and bubblewrap, run the following in a clean checkout:

    lake comparator --config comparator.json

The comparator checks agreement of the statement, permitted axioms and kernel replay. Human review of statement and argument is separate.

## 中文核对说明

请将 Challenge.lean 与论文定理 1 逐项对照。第 5–11 行定义从高位到低位的数码值、合法数码、全数码覆盖和首位非零的标准表示。第 12 行用 L 个 1 定义 R，第 13 行表示从某个阈值起所有长度都满足要求。允许阈值 0 不改变性质，因为可以把阈值增至 1。第 15 行是原闭式，除法由 geom 保证整除。第 16–19 行要求 m ≥ 3、b = 2m，断言公式为正、每个 L ≥ m 都满足全数码条件，以及任意合格正乘数均不小于公式。

请再核对 Solution.lean。第 2 节对应 complement、upperAt；第 3 节对应 Sub、info、product、count；第 4 节对应 zeros、ones、short；第 5 节对应 minTail、longCase、lower；第 6 节对应 tailFormula、closed。paper 汇总这些结论。自动检查不能替代这两项人工核对。
