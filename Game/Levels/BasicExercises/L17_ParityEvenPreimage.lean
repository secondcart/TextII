import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 17
Title "偶数の原像を構成する"

Introduction "
番号から入力を復元してみましょう。正の偶数 `y` が届いたとき、第14問のどちらの式を逆に解けばよいでしょうか。
"

/-- 偶数の原像を構成する。 -/
Statement (y : TextII.PosNat) (h : y.val % 2 = 0) : ∃ p : TextII.PosNat × Bool, TextII.parityMap p = y := by
  Hint (strict := true) "番号が正だという証明を部分型から取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hy := {y}.property`"
  have hy := y.property
  Hint (strict := true) "偶数を与える式を逆に解き、求めた自然数が正だと確かめます。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {y}.val / 2 := by omega`"
  have hp : 0 < y.val / 2 := by omega
  Hint "復元した正の自然数と、それに対応するビットを組にします。"
  Hint (hidden := true) "入力例　`refine ⟨(⟨{y}.val / 2, {hp}⟩, true), ?_⟩`"
  refine ⟨(⟨y.val / 2, hp⟩, true), ?_⟩
  Hint "部分型の等号を自然数の等号に戻します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "選んだビットの規則を使い、割り算と掛け算の式にします。"
  Hint (hidden := true) "入力例　`change 2 * ({y}.val / 2) = {y}.val`"
  change 2 * (y.val / 2) = y.val
  Hint "割り切れるという仮定で計算を仕上げます。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.parityInj

Conclusion "
### 証明を振り返る
正の偶数 `y` は少なくとも 2 なので、`y / 2` は正です。これに `true` を添えると、番号は `2 * (y / 2) = y` になります。余りが 0 という仮定は、割り算で値を失わないことを保証します。
"
