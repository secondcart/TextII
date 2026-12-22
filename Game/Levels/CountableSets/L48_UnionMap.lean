import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 48
Title "依存する直積から和集合への全射"

Introduction "
行番号 n によって置ける値が変わる表を、`Σ n : ℕ, ↥(A n)` と書きます。行の情報を忘れて和集合の元だけを残すと、どこかの元が漏れるでしょうか。
"

/-- 依存する直積から和集合への全射。 -/
Statement {α : Type*} (A : ℕ → Set α) : Function.Surjective (TextII.unionMap A) := by
  Hint "和集合の任意の元を取ります。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "xが所属する集合の添字を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Set.mem_iUnion.mp {x}.property with ⟨n, hn⟩`"
  rcases Set.mem_iUnion.mp x.property with ⟨n, hn⟩
  Hint "添字とその集合の元を証人として選びます。"
  Hint (hidden := true) "入力例　`refine ⟨⟨{n}, ⟨{x}.val, {hn}⟩⟩, ?_⟩`"
  refine ⟨⟨n, ⟨x.val, hn⟩⟩, ?_⟩
  Hint "和集合の部分型の等号を値の等号に帰着します。"
  Hint (hidden := true) "入力例　`apply Subtype.ext`"
  apply Subtype.ext
  Hint "値は同じxです。"
  Hint (hidden := true) "入力例　`rfl`"
  rfl

NewDefinition TextII.unionMap
NewTheorem TextII.countableUnion

Conclusion "
### 証明を振り返る
和集合の一つの元 x を固定すれば、所属条件から x が現れる行 n を取り出せます。n とその行の元を組にして渡せば、値は x のままです。全射性には各 x について原像の存在を示せば十分です。
"
