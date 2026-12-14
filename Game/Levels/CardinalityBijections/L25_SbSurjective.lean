import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 25
Title "定理18.3：構成した写像は全射"

Introduction "g(b) が A* に属するかどうかで、二種類の証人を使い分けます。"

/-- 定理18.3：構成した写像は全射。 -/
Statement {α β : Type*} (f : α → β) (g : β → α) (hg : Function.Injective g) : Function.Surjective (TextII.sbMap f g) := by
  Hint "所属の判定に古典論理を使います。"
  classical
  Hint "終域の任意の元を取ります。"
  intro b
  Hint "g b の所属で分けます。"
  by_cases hb : g b ∈ TextII.sbStar f g
  Hint "中側の証人の存在を使います。"
  exact TextII.sbSurjInside f g hg b hb
  Hint "外側の証人の存在を使います。"
  exact TextII.sbSurjOutside f g hg b hb

NewTheorem TextII.sbSurjOutside

Conclusion "ここで証明した内容を次の問題でも利用します。"
