import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 2
Title "全単射の存在と全単射性"

Introduction "
Equiv は写像と逆写像を持つ構造です。Nonempty はそのような構造が存在することを主張します。
"

/-- 全単射の存在と全単射性。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  Hint (strict := true) "同値を二方向に分けます。最初は `TextII.SameSize {α} {β} → ∃ f, Function.Bijective f` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "全単射の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "存在する Equiv を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint (strict := true) "{e} とその全単射性を証人として渡します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{e}, {e}.bijective⟩`"
  exact ⟨e, e.bijective⟩
  Hint (strict := true) "逆方向では全単射である写像の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "写像と全単射性の証明を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨f, hf⟩`"
  rcases h with ⟨f, hf⟩
  Hint (strict := true) "第17回で学んだ Equiv.ofBijective で構造を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨Equiv.ofBijective {f} {hf}⟩`"
  exact ⟨Equiv.ofBijective f hf⟩

Conclusion "
### 証明を振り返る
逆写像を備えた対応からは全単射の写像が取り出せます。逆に写像が全単射なら、各出力の唯一の原像を使って逆写像を付けられます。
"
