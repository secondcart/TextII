import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 2
Title "有限型も可算である"

Introduction "
第1問の条件を `Fin 3` で試しましょう。0、1、2 という値をそのまま番号にしたとき、違う元に同じ番号が付くことはありますか。
"

/-- 有限型も可算である。 -/
Statement : Countable (Fin 3) := by
  Hint "自然数への単射を構成する目標に変えます。"
  Hint (hidden := true) "入力例　`apply (countable_iff_exists_injective (Fin 3)).mpr`"
  apply (countable_iff_exists_injective (Fin 3)).mpr
  Hint "第18回第42問で使った `Fin` の値を取り出す写像を、番号付けに使いましょう。"
  Hint (hidden := true) "入力例　`refine ⟨Fin.val, ?_⟩`"
  refine ⟨Fin.val, ?_⟩
  Hint "二つの値が等しいと仮定します。"
  Hint (hidden := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint "有限型の元の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Fin.ext`"
  apply Fin.ext
  Hint "目標は `↑{a} = ↑{b}` です。仮定がまさに値の等号です。"
  Hint (hidden := true) "入力例　`exact {hab}`"
  exact hab

Conclusion "
### 証明を振り返る
`Fin.val` は範囲の証明を除き、自然数の値を取り出します。二つの元の値が等しければ `Fin.ext` によって元が等しいので、番号の重複はありません。3 以上の番号は使いません。
"
