import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 6
Title "対角集合はどの行とも異なる"

Introduction "
第3問の対角集合 `D` が行 `f a` と一致すると仮定します。列 `a` で両者の所属条件を比べると、第5問の `P` にはどんな命題が入りますか。
"

/-- 対角集合はどの行とも異なる。 -/
Statement {α : Type*} (f : α → Set α) (a : α) : TextII.cantorDiagonal f ≠ f a := by
  Hint "対角集合とこの行が等しいと仮定してみましょう。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "第3問の所属条件を、行番号 {a} 自身について書き出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hi : {a} ∈ TextII.cantorDiagonal {f} ↔ {a} ∉ {f} {a} := TextII.cantorMemDiagonal {f} {a}`"
  have hi : a ∈ TextII.cantorDiagonal f ↔ a ∉ f a := TextII.cantorMemDiagonal f a
  Hint "{h} を逆向きに使い、{hi} の右辺にある行を対角集合に置き換えましょう。"
  Hint (hidden := true) "入力例　`rw [← {h}] at {hi}`"
  rw [← h] at hi
  Hint "「行番号が対角集合に入る」という命題に第5問を使うと、{hi} と矛盾します。"
  Hint (hidden := true) "入力例　`exact TextII.cantorNotIffNot ({a} ∈ TextII.cantorDiagonal {f}) {hi}`"
  exact TextII.cantorNotIffNot (a ∈ TextII.cantorDiagonal f) hi

NewTheorem TextII.cantorMemDiagonal TextII.cantorNotIffNot

Conclusion "
### 証明を振り返る
`D = f a` を使うと `a ∈ D ↔ a ∉ f a` は `a ∈ D ↔ a ∉ D` になります。第5問でこの同値を否定できるので、どんな `a` に対しても `D ≠ f a` です。
"
