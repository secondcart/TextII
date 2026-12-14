import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 48
Title "依存する直積から和集合への全射"

Introduction "依存する直積から和集合への全射。各段階で仮定とゴールの対応を確認しましょう。"

/-- 依存する直積から和集合への全射。 -/
Statement {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  Hint "和集合の任意の元を取ります。"
  intro x
  Hint "xが所属する集合の添字を取り出します。"
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  Hint "添字とその集合の元を証人として選びます。"
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  Hint "和集合の部分型の等号を値の等号に帰着します。"
  apply Subtype.ext
  Hint "値は同じxです。"
  rfl

NewDefinition TextII.unionMap
NewTheorem TextII.countableUnion

Conclusion "証明完了。ここで確認した内容を次の問題でも利用します。"
