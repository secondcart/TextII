import Game.Topics.SetFamilies

World "SetFamilies"
Level 13
Title "全体集合 U を明示した空の共通部分"

Introduction "
relInter U A は U への所属と、すべての添字への所属を要求します。添字が空の場合にも U への条件は消えません。
"

/-- 全体集合 U を明示した空の共通部分。 -/
Statement {α ι : Type*} [IsEmpty ι] (U : Set α) (A : ι → Set α) : TextII.relInter U A = U := by
  Hint (strict := true) "空の族を U の中で交わしたときに何が残るか、所属条件を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "相対的な共通部分では U への所属と、すべての添字に関する所属が要求されます。"
  Hint (hidden := true) (strict := true) "入力例　`change ({x} ∈ {U} ∧ ∀ i, {x} ∈ {A} i) ↔ {x} ∈ {U}`"
  change (x ∈ U ∧ ∀ i, x ∈ A i) ↔ x ∈ U
  Hint (strict := true) "U への所属を取り出す向きと、それだけで十分なことを示す向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "両方の条件を満たすという仮定を受け取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "連言の第一条件だけが U への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.1`"
  exact h.1
  Hint (strict := true) "逆向きでは、元が U に入っていることから始めます。"
  Hint (hidden := true) (strict := true) "入力例　`intro hu`"
  intro hu
  Hint (strict := true) "最初の条件には U への所属を使い、残る全称命題に集中します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{hu}, ?_⟩`"
  refine ⟨hu, ?_⟩
  Hint (strict := true) "任意の添字についての主張なので、添字を一つ仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro i`"
  intro i
  Hint (strict := true) "添字は存在しないはずなので矛盾です。結局、U への所属以外に制約は加わりません。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim (IsEmpty.false {i})`"
  exact False.elim (IsEmpty.false i)

NewDefinition TextII.relInter

Conclusion "
### 証明を振り返る
U への所属は必要ですが、それ以上の条件を課す添字は一つもありません。したがって U の元がすべて残り、相対的な共通部分は U です。
"
