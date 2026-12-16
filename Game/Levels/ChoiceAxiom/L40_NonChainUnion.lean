import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 40
Title "反例：2の倍数と3の倍数の和集合はイデアルでない"

Introduction "
二つのイデアルの和集合が常にイデアルになるわけではありません。2の倍数と3の倍数の和集合は加法の閉性を満たしません。
"

/-- 反例：2の倍数と3の倍数の和集合はイデアルでない。 -/
Statement : ¬ TextII.ProperIdeal (TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3) := by
  Hint (strict := true) "和集合が真のイデアルであると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "2 は2の倍数なので和集合に属します。途中で使う `2 ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩`"
  have h2 : (2 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inl ⟨1, by norm_num⟩
  Hint (strict := true) "3 は3の倍数なので和集合に属します。途中で使う `3 ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩`"
  have h3 : (3 : ℤ) ∈ TextII.choiceMultiples 2 ∪ TextII.choiceMultiples 3 := Or.inr ⟨1, by norm_num⟩
  Hint (strict := true) "加法の閉性から2+3が和集合に属するはずです。"
  Hint (hidden := true) (strict := true) "入力例　`have h5 := {h}.2.1 2 3 {h2} {h3}`"
  have h5 := h.2.1 2 3 h2 h3
  Hint (strict := true) "和集合への所属を整除の選言に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at {h5}`"
  change (2 : ℤ) ∣ (2 + 3) ∨ (3 : ℤ) ∣ (2 + 3) at h5
  Hint (strict := true) "5 は2でも3でも割り切れないので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h5}`"
  norm_num at h5

NewDefinition TextII.choiceMultiples
NewTheorem TextII.idealUnionBound

Conclusion "
### 証明を振り返る
2 と 3 はどちらも和集合に入りますが、和の 5 は 2 の倍数でも 3 の倍数でもありません。比較できない二つのイデアルでは加法の閉性が崩れます。
"
