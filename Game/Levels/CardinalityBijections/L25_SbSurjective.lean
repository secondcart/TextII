import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 25
Title "構成した写像は全射"

Introduction "
第23・24問を使って、どんな b にも原像があることを示しましょう。場合分けに使うのは、終域の元 b でしょうか、それとも定義域に移した点でしょうか。
"

/-- 構成した写像は全射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  Hint "終域の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro b`"
  intro b
  Hint (strict := true) "{g} {b} の所属で分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hb : {g} {b} ∈ TextII.sbStar {f} {g}`"
  by_cases hb : g b ∈ TextII.sbStar f g
  Hint "内側の証人の存在を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbSurjInside {f} {g} {hg} {b} {hb}`"
  exact TextII.sbSurjInside f g hg b hb
  Hint "外側の証人の存在を使います。"
  Hint (hidden := true) "入力例　`exact TextII.sbSurjOutside {f} {g} {hg} {b} {hb}`"
  exact TextII.sbSurjOutside f g hg b hb

NewTheorem TextII.sbSurjOutside

Conclusion "
### 紙の証明
b を任意に取り、`by_cases` で `g b` が `A*` に入るかを排中律によって分けます。内側なら一段戻って f の原像を使い、外側なら `g b` 自身を入力に選びます。いずれの場合も b に届くので全射です。
"
