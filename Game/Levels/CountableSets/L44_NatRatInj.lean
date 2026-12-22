import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 44
Title "自然数から有理数への単射"

Introduction "
第43問の「可算」だけでは有限の可能性が残ります。自然数を分母 1 の有理数に移すと、別の二つの自然数が同じ値になることはありますか。
"

/-- 自然数から有理数への単射。 -/
Statement : Function.Injective (fun n : ℕ => (n : ℚ)) := by
  Hint "有理数として等しい二つの自然数を取ります。"
  Hint (hidden := true) "入力例　`intro a b h`"
  intro a b h
  Hint "写像を適用した等号を、有理数への型変換が等しいという形に直します。"
  Hint (hidden := true) "入力例　`change ({a} : ℚ) = ({b} : ℚ) at {h}`"
  change (a : ℚ) = (b : ℚ) at h
  Hint "有理数への型変換を取り除き、自然数の等号を示します。"
  Hint (hidden := true) "入力例　`exact_mod_cast {h}`"
  exact_mod_cast h

NewTheorem TextII.rationalsCountable

Conclusion "
### 証明を振り返る
自然数を有理数に移した後の等号は `exact_mod_cast` で自然数の等号に戻せます。したがってこの写像は単射で、有理数は少なくとも自然数と同じだけあります。
"
