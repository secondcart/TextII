import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 35
Title "同じ濃度でも順序同型とは限らない"

Introduction "同じ濃度でも順序同型とは限らない。定義と既習の定理を一つずつ使いましょう。"

/-- 同じ濃度でも順序同型とは限らない。 -/
Statement : TextII.SameSize TextII.PosNat ℤ ∧ ¬ (∃ f : TextII.PosNat → ℤ, Function.Bijective f ∧ Monotone f) := by
  Hint "濃度の一致と順序同型の不存在を別々に示します。"
  constructor
  Hint "第18ワールドで証明した演習18.5を利用します。"
  exact TextII.exercise18_5
  Hint "今回証明した不存在を利用します。"
  exact TextII.noOrderBijection

NewTheorem TextII.noOrderBijection TextII.exercise18_5

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
