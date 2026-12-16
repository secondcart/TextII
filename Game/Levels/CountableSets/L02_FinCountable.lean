import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 2
Title "有限型も可算である"

Introduction "有限型も可算である。各段階で仮定とゴールの対応を確認しましょう。"

/-- 有限型も可算である。 -/
Statement : Countable (Fin 3) := by
  Hint "自然数への単射を構成する目標に変えます。"
  Hint (hidden := true) "入力例：`apply (countable_iff_exists_injective (Fin 3)).mpr`。変数名は画面に合わせてください。"
  apply (countable_iff_exists_injective (Fin 3)).mpr
  Hint "番号の値を自然数として取り出す写像を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨fun i : Fin 3 => i.val, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨fun i : Fin 3 => i.val, ?_⟩
  Hint "二つの値が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "有限型の元の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Fin.ext`。変数名は画面に合わせてください。"
  apply Fin.ext
  Hint "仮定がまさに値の等号です。"
  Hint (hidden := true) "入力例：`exact hab`。変数名は画面に合わせてください。"
  exact hab


Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 自然数への単射を構成する目標に変えます。 Lean：`apply (countable_iff_exists_injective (Fin 3)).mpr`\n2. 現在のゴールに対応する証明操作を行う。 番号の値を自然数として取り出す写像を選びます。 Lean：`refine ⟨fun i : Fin 3 => i.val, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 二つの値が等しいと仮定します。 Lean：`intro a b hab`\n4. 結論を導く定理の前提を新たな目標とする。 有限型の元の等号を値の等号に帰着します。 Lean：`apply Fin.ext`\n5. 得られた証明を現在の結論に適用する。 仮定がまさに値の等号です。 Lean：`exact hab`"
