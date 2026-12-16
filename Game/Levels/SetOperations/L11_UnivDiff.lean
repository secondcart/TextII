import Game.Topics.SetOperations

World "SetOperations"
Level 11
Title "全体型と相対補集合"

Introduction "
Set.univ は型 α のすべての元からなる集合で、所属条件は True です。集合の外延性から証明します。
"

/-- 全体型と相対補集合。 -/
Statement {α : Type*} (A : Set α) : (Set.univ : Set α) \ A = Aᶜ := by
  Hint (strict := true) "全体集合から A を除いた集合と A の補集合で、同じ元が残るかを比べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "どの元も全体集合には必ず入ります。差集合の最初の条件を真と読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (True ∧ {x} ∉ {A}) ↔ {x} ∉ {A}`"
  change (True ∧ x ∉ A) ↔ x ∉ A
  Hint (strict := true) "二つの条件から一つを取り出す向きと、条件を一つ付け足す向きを分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず、全体に入り A には属さないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "連言の後半だけ取り出せば、A には属さないことが分かります。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2
  Hint (strict := true) "逆に、A に属さないことが与えられたとします。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "無条件に真である第一条件を、A に属さないという仮定に添えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨True.intro, {h}⟩`"
  exact ⟨True.intro, h⟩

NewDefinition Set.univ

Conclusion "
### 証明を振り返る
型全体のどの元も全体集合に入ります。全体集合から A を引いたときに残る条件は、ただ一つ、A に属さないことです。
"
