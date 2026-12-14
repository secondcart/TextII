import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 2
Title "全単射の存在と全単射性"

Introduction "Equiv は写像と逆写像を持つ構造です。Nonempty はそのような構造が存在することを主張します。"

/-- 全単射の存在と全単射性。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  Hint "同値を二方向に分けます。"
  constructor
  Hint "全単射の存在を仮定します。"
  intro h
  Hint "存在する Equiv を取り出します。"
  rcases h with ⟨e⟩
  Hint "e とその全単射性を証人として渡します。"
  exact ⟨e, e.bijective⟩
  Hint "逆方向では全単射である写像の存在を仮定します。"
  intro h
  Hint "写像と全単射性の証明を取り出します。"
  rcases h with ⟨f, hf⟩
  Hint "第17回で学んだ Equiv.ofBijective で構造を作ります。"
  exact ⟨Equiv.ofBijective f hf⟩

Conclusion "ここで証明した内容を次の問題でも利用します。"
