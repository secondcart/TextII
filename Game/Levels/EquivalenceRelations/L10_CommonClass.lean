import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 10
Title "命題11.4(1)：共通の元を持つ同値類は一致"

Introduction "共通の元 x の存在を仮定します。対称性と推移性で a と b の関係を得てから外延性を使います。共通部分が空でないという教科書の仮定とは古典論理の下で同値です。"

/-- 命題11.4(1)：共通の元を持つ同値類は一致。表示された命題を証明してください。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  Hint "共通の元 x と二つの所属条件を取り出します。"
  rcases hc with ⟨x, hxa, hxb⟩
  Hint "一つ目の所属を関係に変えます。"
  change R x a at hxa
  Hint "二つ目の所属を関係に変えます。"
  change R x b at hxb
  Hint "対称性で x から a への関係を逆にします。"
  have hax : R a x := h.symm hxa
  Hint "a から x、x から b を推移性でつなぎます。"
  have hab : R a b := h.trans hax hxb
  Hint "外延性を一段適用して集合の等号を所属の同値に変えます。"
  apply Set.ext
  Hint "任意の元 y を取ります。"
  intro y
  Hint "両側の所属を関係に翻訳します。"
  change R y a ↔ R y b
  Hint "同値の二方向を分けます。"
  constructor
  Hint "y と a の関係を仮定します。"
  intro hya
  Hint "y から a、a から b をつなぎます。"
  exact h.trans hya hab
  Hint "逆方向では y と b の関係を仮定します。"
  intro hyb
  Hint "y から b、b から a をつなぎます。"
  exact h.trans hyb (h.symm hab)


Conclusion "同値類は完全に一致するか、交わらないかのどちらかです。"
