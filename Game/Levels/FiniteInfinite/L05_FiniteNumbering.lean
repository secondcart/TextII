import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 5
Title "有限性から番号付けを得る"

Introduction "
有限であることと列挙データは違います。letI で局所的な型クラスの情報を追加できます。Nonempty (α ≃ β) は全単射が存在するという命題で、α ≃ β は全単射と逆写像を持つ構造の型です。
"

/-- 有限性から番号付けを得る。 -/
Statement {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  Hint (strict := true) "有限性から Fintype を作り局所インスタンスとして登録します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Fintype {α} := Fintype.ofFinite {α}`"
  letI : Fintype α := Fintype.ofFinite α
  Hint (strict := true) "番号の個数として Fintype.card {α} を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨Fintype.card {α}, ?_⟩`"
  refine ⟨Fintype.card α, ?_⟩
  Hint (strict := true) "既存の全単射を Nonempty の証人として与えます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Fintype.equivFin {α}⟩`"
  exact ⟨Fintype.equivFin α⟩

NewTactic «letI»
NewDefinition Fintype.ofFinite Fintype.equivFin

Conclusion "
### 証明を振り返る
有限型には重複や欠番のない番号付けが存在します。どの番号付けを採用するかを決める前でも、ある Fin n と全単射があることは言えます。
"
