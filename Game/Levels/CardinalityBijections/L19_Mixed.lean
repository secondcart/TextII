import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 19
Title "単射性の核心：中側と外側の衝突はない"

Introduction "A* が合成写像について閉じているからこそ、異なる分岐の出力が一致することはありません。"

/-- 単射性の核心：中側と外側の衝突はない。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a b : α) (ha : a ∈ TextII.sbStar f g) (hb : b ∉ TextII.sbStar f g) : TextII.sbMap f g a ≠ TextII.sbMap f g b := by
  Hint "出力が等しいと仮定します。"
  Hint (hidden := true) "入力例：`intro heq`。変数名は画面に合わせてください。"
  intro heq
  Hint "中側の出力を f a に書き換えます。"
  Hint (hidden := true) "入力例：`rw [TextII.sbInside f g a ha] at heq`。変数名は画面に合わせてください。"
  rw [TextII.sbInside f g a ha] at heq
  Hint (strict := true) "両辺に g を適用して外側の計算規則をつなげます。"
  Hint (hidden := true) "入力例：`have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)`。変数名は画面に合わせてください。"
  have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)
  Hint (strict := true) "閉性により g (f a) は A* に属します。"
  Hint (hidden := true) "入力例：`have hm := TextII.sbStarClosed f g a ha`。変数名は画面に合わせてください。"
  have hm := TextII.sbStarClosed f g a ha
  Hint "g (f a) を b に置き換えます。"
  Hint (hidden := true) "入力例：`rw [hab] at hm`。変数名は画面に合わせてください。"
  rw [hab] at hm
  Hint "b が外側である仮定と矛盾します。"
  Hint (hidden := true) "入力例：`exact hb hm`。変数名は画面に合わせてください。"
  exact hb hm

NewTheorem TextII.sbBothOutside

Conclusion "ここで証明した内容を次の問題でも利用します。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 出力が等しいと仮定します。 Lean：`intro heq`\n2. 等式または同値を用いて書き換える。 中側の出力を f a に書き換えます。 Lean：`rw [TextII.sbInside f g a ha] at heq`\n3. 後で利用する中間結果を証明する。 両辺に g を適用して外側の計算規則をつなげます。 Lean：`have hab : g (f a) = b := (congrArg g heq).trans (TextII.sbOutside f g b hb)`\n4. 後で利用する中間結果を証明する。 閉性により g (f a) は A* に属します。 Lean：`have hm := TextII.sbStarClosed f g a ha`\n5. 等式または同値を用いて書き換える。 g (f a) を b に置き換えます。 Lean：`rw [hab] at hm`\n6. 得られた証明を現在の結論に適用する。 b が外側である仮定と矛盾します。 Lean：`exact hb hm`"
