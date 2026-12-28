import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 18
Title "奇数の原像を構成する"

Introduction "
第17問と違い、今度の番号は奇数です。`2n − 1` の計算をどの順に戻せば、最小の奇数にも使える方法になるでしょうか。
"

/-- 奇数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 ≠ 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint (strict := true) "入力の候補の正値性に使うため、番号の正値性を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := {y}.property`"
  have hy := y.property
  Hint (strict := true) "奇数を与える式を逆に解き、割り算の結果が正だと示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < ({y}.val + 1) / 2 := by omega`"
  have hp : 0 < (y.val + 1) / 2 := by omega
  Hint "計算した値に正値性の証明を付け、奇数を作るビットと組にします。"
  Hint (hidden := true) "入力例　`refine ⟨(⟨({y}.val + 1) / 2, {hp}⟩, false), ?_⟩`"
  refine ⟨(⟨(y.val + 1) / 2, hp⟩, false), ?_⟩
  Hint "部分型の元の値を比べれば十分です。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "奇数を作る規則に戻して、復元した数を代入します。"
  Hint (hidden := true) "入力例　`change 2 * (({y}.val + 1) / 2) - 1 = {y}.val`"
  change 2 * ((y.val + 1) / 2) - 1 = y.val
  Hint "余りが 0 ではないことを使って元の番号に戻します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.parityEvenPreimage

Conclusion "
### 証明を振り返る
奇数 `y` に 1 を足すと正の偶数になります。`(y + 1) / 2` と `false` を組にすれば、二倍してから 1 を引いて `y` に戻ります。`y = 1` の場合も第1成分は正です。
"
