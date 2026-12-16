import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 12
Title "演習28.5：同値類の等号と同値関係"

Introduction "第11ワールドの eqClass を再利用します。商型の等号ではなく、集合としての同値類の等号です。"

/-- 演習28.5：同値類の等号と同値関係。 -/
Statement {α : Type*} (r : α → α → Prop) (hr : Equivalence r) (a b : α) : TextII.eqClass r a = TextII.eqClass r b ↔ r a b := by
  Hint "二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "同値類が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint (strict := true) "反射性から代表元は自身の同値類に属します。"
  Hint (hidden := true) "入力例：`have ha : a ∈ TextII.eqClass r a := hr.refl a`。変数名は画面に合わせてください。"
  have ha : a ∈ TextII.eqClass r a := hr.refl a
  Hint "同値類の等号で所属を書き換えます。"
  Hint (hidden := true) "入力例：`rw [h] at ha`。変数名は画面に合わせてください。"
  rw [h] at ha
  Hint "定義を展開すると求める関係です。"
  Hint (hidden := true) "入力例：`exact ha`。変数名は画面に合わせてください。"
  exact ha
  Hint "代表元が同値であると仮定します。"
  Hint (hidden := true) "入力例：`intro hab`。変数名は画面に合わせてください。"
  intro hab
  Hint "集合の外延性を使います。"
  Hint (hidden := true) "入力例：`ext x`。変数名は画面に合わせてください。"
  ext x
  Hint "所属条件を展開します。"
  Hint (hidden := true) "入力例：`change r x a ↔ r x b`。変数名は画面に合わせてください。"
  change r x a ↔ r x b
  Hint "二方向を示します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左の同値類への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hxa`。変数名は画面に合わせてください。"
  intro hxa
  Hint "推移性を利用します。"
  Hint (hidden := true) "入力例：`exact hr.trans hxa hab`。変数名は画面に合わせてください。"
  exact hr.trans hxa hab
  Hint "右の同値類への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro hxb`。変数名は画面に合わせてください。"
  intro hxb
  Hint "対称性と推移性を利用します。"
  Hint (hidden := true) "入力例：`exact hr.trans hxb (hr.symm hab)`。変数名は画面に合わせてください。"
  exact hr.trans hxb (hr.symm hab)

NewTheorem TextII.imagePreimageIffSurjective

Conclusion "この問題をクリアしました。どの仮定をどこで使ったか振り返りましょう。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二方向に分けます。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 同値類が等しいと仮定します。 Lean：`intro h`\n3. 後で利用する中間結果を証明する。 反射性から代表元は自身の同値類に属します。 Lean：`have ha : a ∈ TextII.eqClass r a := hr.refl a`\n4. 等式または同値を用いて書き換える。 同値類の等号で所属を書き換えます。 Lean：`rw [h] at ha`\n5. 得られた証明を現在の結論に適用する。 定義を展開すると求める関係です。 Lean：`exact ha`\n6. 仮定を置くか、任意の対象を固定する。 代表元が同値であると仮定します。 Lean：`intro hab`\n7. 対象の等しさを成分ごとの条件に帰着する。 集合の外延性を使います。 Lean：`ext x`\n8. 定義上等しい具体的な式に読み替える。 所属条件を展開します。 Lean：`change r x a ↔ r x b`\n9. 結論を構成する条件を個別に示す。 二方向を示します。 Lean：`constructor`\n10. 仮定を置くか、任意の対象を固定する。 左の同値類への所属を仮定します。 Lean：`intro hxa`\n11. 得られた証明を現在の結論に適用する。 推移性を利用します。 Lean：`exact hr.trans hxa hab`\n12. 仮定を置くか、任意の対象を固定する。 右の同値類への所属を仮定します。 Lean：`intro hxb`\n13. 得られた証明を現在の結論に適用する。 対称性と推移性を利用します。 Lean：`exact hr.trans hxb (hr.symm hab)`"
