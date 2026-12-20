import Game.Topics.Bijections

World "Bijections"
Level 4
Title "一次写像は全射"

Introduction "
第2問で単射と分かった一次写像に、出力として好きな実数 y を注文できますか。`2 * x + 1 = y` を満たす入力を y を使って表してみましょう。
"

/-- 一次写像は全射。 -/
Statement : Function.Surjective TextII.affine := by
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例　`intro y`"
  intro y
  Hint "2x + 1 = {y} を x について解くと、入力をどう表せますか。"
  Hint (hidden := true) "入力例　`refine ⟨({y} - 1) / 2, ?_⟩`"
  refine ⟨(y - 1) / 2, ?_⟩
  Hint "選んだ入力を一次式に代入した等式に直しましょう。"
  Hint (hidden := true) "入力例　`change 2 * (({y} - 1) / 2) + 1 = {y}`"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint "選んだ証人が実際に {y} を与えることを計算で確認します。"
  Hint (hidden := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
任意の実数 y に対し、x = (y − 1)/2 とすれば 2x + 1 = y です。方程式を逆に解いた式が全射性の証人になります。
"
