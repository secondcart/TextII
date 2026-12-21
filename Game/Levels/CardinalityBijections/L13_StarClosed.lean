import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 13
Title "A* は合成写像について閉じている"

Introduction "
第12問で a を含む段階が一つ分かりました。そこから一往復した点は、どの段階に現れますか。
"

/-- A* は合成写像について閉じている。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (a : α) (ha : a ∈ TextII.sbStar f g) : g (f a) ∈ TextII.sbStar f g := by
  Hint (strict := true) "所属する段階 n を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases (TextII.sbStarMem {f} {g} {a}).mp {ha} with ⟨n, hn⟩`"
  rcases (TextII.sbStarMem f g a).mp ha with ⟨n, hn⟩
  Hint "和集合への所属を存在命題に変換します。"
  Hint (hidden := true) "入力例　`apply (TextII.sbStarMem {f} {g} ({g} ({f} {a}))).mpr`"
  apply (TextII.sbStarMem f g (g (f a))).mpr
  Hint "一往復すると、段階の番号はどう変わりますか。"
  Hint (hidden := true) "入力例　`refine ⟨{n} + 1, ?_⟩`"
  refine ⟨n + 1, ?_⟩
  Hint "一往復の出発点はどの元ですか。その段階への所属はすでに分かっています。"
  Hint (hidden := true) "入力例　`exact ⟨{a}, {hn}, rfl⟩`"
  exact ⟨a, hn, rfl⟩

NewTheorem TextII.sbStarMem

Conclusion "
### 証明を振り返る
`a ∈ Aₙ` なら、一往復した `g (f a)` は Aₙ₊₁ に入ります。したがって `A*` の元から出発する限り、何度往復しても外には出ません。この閉性を第19問で使います。
"
