import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 2
Title "有限型も可算である"

Introduction "
「可算」は自然数へ単射があることです。有限の型もここに含みます。自然数と全単射がある場合だけを「可算無限」と呼びます。

自然数への単射を構成する目標に変えます。
"

/-- 有限型も可算である。 -/
Statement : Countable (Fin 3) := by
  Hint (strict := true) "自然数への単射を構成する目標に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply (countable_iff_exists_injective (Fin 3)).mpr`"
  apply (countable_iff_exists_injective (Fin 3)).mpr
  Hint (strict := true) "番号の値を自然数として取り出す写像を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨fun i : Fin 3 => i.val, ?_⟩`"
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  Hint (strict := true) "二つの値が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a b hab`"
  intro a b hab
  Hint (strict := true) "有限型の元の等号を値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`apply Fin.ext`"
  apply Fin.ext
  Hint (strict := true) "目標は `↑{a} = ↑{b}` です。仮定がまさに値の等号です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hab}`"
  exact hab

Conclusion "
### 証明を振り返る
Fin 3 の各元に、その値である 0、1、2 を割り当てれば重複しません。有限個しか番号を使わなくても可算性が成り立ちます。
"
