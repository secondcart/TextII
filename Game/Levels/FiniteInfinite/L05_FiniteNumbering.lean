import Game.Topics.FiniteInfinite

World "FiniteInfinite"
Level 5
Title "有限性から番号付けを得る"

Introduction "有限であることと列挙データは違います。letI で局所的な型クラスの情報を追加できます。Nonempty (α ≃ β) は全単射が存在するという命題で、α ≃ β は全単射と逆写像を持つ構造の型です。"

/-- 有限性から番号付けを得る。 -/
Statement {α : Type*} [Finite α] : ∃ n : ℕ, Nonempty (α ≃ Fin n) := by
  Hint "有限性から Fintype を作り局所インスタンスとして登録します。"
  Hint (hidden := true) "入力例：`letI : Fintype α := Fintype.ofFinite α`。変数名は画面に合わせてください。"
  letI : Fintype α := Fintype.ofFinite α
  Hint "番号の個数として Fintype.card α を選びます。"
  Hint (hidden := true) "入力例：`refine ⟨Fintype.card α, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨Fintype.card α, ?_⟩
  Hint "既存の全単射を Nonempty の証人として与えます。"
  Hint (hidden := true) "入力例：`exact ⟨Fintype.equivFin α⟩`。変数名は画面に合わせてください。"
  exact ⟨Fintype.equivFin α⟩

NewTactic «letI»
NewDefinition Fintype.ofFinite Fintype.equivFin

Conclusion "有限集合の定義に対応する番号付けを得ました。\n\n### 証明の流れとLeanの対応\n1. 現在のゴールに対応する証明操作を行う。 有限性から Fintype を作り局所インスタンスとして登録します。 Lean：`letI : Fintype α := Fintype.ofFinite α`\n2. 現在のゴールに対応する証明操作を行う。 番号の個数として Fintype.card α を選びます。 Lean：`refine ⟨Fintype.card α, ?_⟩`\n3. 得られた証明を現在の結論に適用する。 既存の全単射を Nonempty の証人として与えます。 Lean：`exact ⟨Fintype.equivFin α⟩`"
