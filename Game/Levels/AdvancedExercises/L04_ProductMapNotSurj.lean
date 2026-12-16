import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 4
Title "演習29.1：直積を作る写像は一般には全射でない"

Introduction "全射でないことを示すには、一つ到達できない集合を見つければ十分です。"

/-- 演習29.1：直積を作る写像は一般には全射でない。 -/
Statement : ¬ Function.Surjective (TextII.productMap (α := Bool) (β := Bool)) := by
  Hint "全射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "対角集合の原像となる二つの集合を取り出します。"
  Hint (hidden := true) "入力例：`rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩`。変数名は画面に合わせてください。"
  rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩
  Hint "直積写像の定義を展開します。"
  Hint (hidden := true) "入力例：`change S ×ˢ T = TextII.diagonalTwo at h`。変数名は画面に合わせてください。"
  change S ×ˢ T = TextII.diagonalTwo at h
  Hint "対角二点の所属を取り出します。"
  Hint (hidden := true) "入力例：`rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩`。変数名は画面に合わせてください。"
  rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩
  Hint "直積側の所属に書き換えます。"
  Hint (hidden := true) "入力例：`rw [← h] at h00 h11`。変数名は画面に合わせてください。"
  rw [← h] at h00 h11
  Hint (strict := true) "成分を組み替える補助定理を使います。"
  Hint (hidden := true) "入力例：`have h01 := TextII.productCross S T false true false true h00 h11`。変数名は画面に合わせてください。"
  have h01 := TextII.productCross S T false true false true h00 h11
  Hint "対角集合側に書き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at h01`。変数名は画面に合わせてください。"
  rw [h] at h01
  Hint "交差点は対角集合に属さないので矛盾です。"
  Hint (hidden := true) "入力例：`exact TextII.diagonalTwoMissing h01`。変数名は画面に合わせてください。"
  exact TextII.diagonalTwoMissing h01

NewDefinition TextII.productMap
NewTheorem TextII.diagonalTwoMissing

Conclusion "この問題をクリアしました。証明の各段階で使った定義と定理を振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 全射性を仮定します。 Lean：`intro hf`\n2. 仮定を分解し、必要な証人や条件を取り出す。 対角集合の原像となる二つの集合を取り出します。 Lean：`rcases hf TextII.diagonalTwo with ⟨⟨S,T⟩, h⟩`\n3. 定義上等しい具体的な式に読み替える。 直積写像の定義を展開します。 Lean：`change S ×ˢ T = TextII.diagonalTwo at h`\n4. 仮定を分解し、必要な証人や条件を取り出す。 対角二点の所属を取り出します。 Lean：`rcases TextII.diagonalTwoMembers with ⟨h00,h11⟩`\n5. 等式または同値を用いて書き換える。 直積側の所属に書き換えます。 Lean：`rw [← h] at h00 h11`\n6. 後で利用する中間結果を証明する。 成分を組み替える補助定理を使います。 Lean：`have h01 := TextII.productCross S T false true false true h00 h11`\n7. 等式または同値を用いて書き換える。 対角集合側に書き換えます。 Lean：`rw [h] at h01`\n8. 得られた証明を現在の結論に適用する。 交差点は対角集合に属さないので矛盾です。 Lean：`exact TextII.diagonalTwoMissing h01`"
