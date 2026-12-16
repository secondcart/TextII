import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 22
Title "有限部分集合から有限集合への変換は単射"

Introduction "変換の単射性は元の情報が復元できることから従います。"

/-- 有限部分集合から有限集合への変換は単射。 -/
Statement (α : Type*) : Function.Injective (TextII.finiteSubsetToFinset (α := α)) := by
  Hint "二つの変換結果が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro S T h`。変数名は画面に合わせてください。"
  intro S T h
  Hint "部分型の等号を集合の等号に帰着します。"
  Hint (hidden := true) "入力例：`apply Subtype.ext`。変数名は画面に合わせてください。"
  apply Subtype.ext
  Hint (strict := true) "両辺を通常の集合に変換します。"
  Hint (hidden := true) "入力例：`have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h`。変数名は画面に合わせてください。"
  have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h
  Hint "往復変換によって元の集合の等号を得ます。"
  Hint (hidden := true) "入力例：`rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he`。変数名は画面に合わせてください。"
  rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he
  Hint "その等号が目標です。"
  Hint (hidden := true) "入力例：`exact he`。変数名は画面に合わせてください。"
  exact he

NewTheorem TextII.finiteSubsetRoundtrip

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 二つの変換結果が等しいと仮定します。 Lean：`intro S T h`\n2. 結論を導く定理の前提を新たな目標とする。 部分型の等号を集合の等号に帰着します。 Lean：`apply Subtype.ext`\n3. 後で利用する中間結果を証明する。 両辺を通常の集合に変換します。 Lean：`have he : (TextII.finiteSubsetToFinset S : Set α) = (TextII.finiteSubsetToFinset T : Set α) := congrArg (fun U : Finset α => (U : Set α)) h`\n4. 等式または同値を用いて書き換える。 往復変換によって元の集合の等号を得ます。 Lean：`rw [TextII.finiteSubsetRoundtrip S, TextII.finiteSubsetRoundtrip T] at he`\n5. 得られた証明を現在の結論に適用する。 その等号が目標です。 Lean：`exact he`"
