import Game.Topics.SetOperations

World "SetOperations"
Level 6
Title "共通部分は元の集合の部分集合"

Introduction "
第5問では一つの元について共通部分への所属を使いました。今度は同じ考え方を第6回の包含の定義に結び付けます。この包含が等号になるのはどんな場合でしょうか。
"

/-- 共通部分は元の集合の部分集合。 -/
Statement {α : Type*} (A B : Set α) : A ∩ B ⊆ A := by
  Hint "包含を示すため、共通部分から元を一つ取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "共通部分に入るなら、A と B の両方への所属が得られます。それぞれ取り出しましょう。"
  Hint (hidden := true) "入力例　`rcases {hx} with ⟨ha, hb⟩`"
  rcases hx with ⟨ha, hb⟩
  Hint "目的地は A です。共通部分から得た一つ目の条件が使えます。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha

Conclusion "
### 証明を振り返る
A と B の双方に入る元は、必ず A に入ります。この包含が等号になるのは A の元がすべて B にも入る場合です。
"
