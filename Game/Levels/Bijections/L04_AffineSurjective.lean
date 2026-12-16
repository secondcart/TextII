import Game.Topics.Bijections

World "Bijections"
Level 4
Title "一次写像は全射"

Introduction "
単射は同じ出力を生む入力が高々一つであること、全射は各出力に少なくとも一つ入力があることです。

出力 y を指定されたとき、どの入力から y に到達するかを考えます。
"

/-- 一次写像は全射。 -/
Statement : Function.Surjective TextII.affine := by
  Hint (strict := true) "任意の出力 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "2x+1={y} を x について解き、証人を ({y}-1)/2 と選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨({y} - 1) / 2, ?_⟩`"
  refine ⟨(y - 1) / 2, ?_⟩
  Hint (strict := true) "affine の定義を展開します。目標を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * (({y} - 1) / 2) + 1 = {y}`"
  change 2 * ((y - 1) / 2) + 1 = y
  Hint (strict := true) "選んだ証人が実際に {y} を与えることを計算で確認します。"
  Hint (hidden := true) (strict := true) "入力例　`ring`"
  ring

Conclusion "
### 証明を振り返る
任意の実数 y に対し、x = (y − 1)/2 とすれば 2x + 1 = y です。方程式を逆に解いた式が全射性の証人になります。
"
