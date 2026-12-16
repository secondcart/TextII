import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 6
Title "対角集合はどの像とも異なる"

Introduction "
集合が異なることを示すには、一つの元の所属条件が異なるだけで十分です。ここでは入力 a 自身を使います。
"

/-- 対角集合はどの像とも異なる。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  Hint (strict := true) "集合が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "対角集合の所属条件を取り出します。途中で使う `{a} ∈ TextII.cantorDiagonal {f} ↔ {a} ∉ {f} {a}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {a} ∈ TextII.cantorDiagonal {f} ↔ {a} ∉ {f} {a} := TextII.cantorMemDiagonal {f} {a}`"
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  Hint (strict := true) "仮定 {h} を逆方向に使い、右側の {f} {a} を対角集合に置き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [← {h}] at {hi}`"
  rw [← h] at hi
  Hint (strict := true) "所属命題が自身の否定と同値になることはありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.cantorNotIffNot ({a} ∈ TextII.cantorDiagonal {f}) {hi}`"
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

NewTheorem TextII.cantorMemDiagonal TextII.cantorNotIffNot

Conclusion "
### 証明を振り返る
対角集合が f x と等しければ、x の所属は自分自身の否定と同値になります。矛盾するので、どの x を選んでも両者は違います。
"
