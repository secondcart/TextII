import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 2
Title "全単射の存在と全単射性"

Introduction "
第1問の `α ≃ β` と第14回の `Function.Bijective f` をどう結び付けられますか。どちらの向きで逆写像を作る必要があるか考えましょう。
"

/-- 全単射の存在と全単射性。 -/
Statement {α β : Type*} : TextII.SameSize α β ↔ ∃ f : α → β, Function.Bijective f := by
  Hint "同値を二方向に分けます。最初は `TextII.SameSize {α} {β} → ∃ f, Function.Bijective f` です。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "全単射の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "存在する `Equiv` を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨e⟩`"
  rcases h with ⟨e⟩
  Hint "{e} とその全単射性を証人として渡します。"
  Hint (hidden := true) "入力例　`exact ⟨{e}, {e}.bijective⟩`"
  exact ⟨e, e.bijective⟩
  Hint "逆方向では全単射である写像の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "写像と全単射性の証明を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨f, hf⟩`"
  rcases h with ⟨f, hf⟩
  Hint "第17回で学んだ `Equiv.ofBijective` で構造を作ります。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {f} {hf}⟩`"
  exact ⟨Equiv.ofBijective f hf⟩

Conclusion "
### 証明を振り返る
逆写像付きの対応 e があれば、`e.bijective` で全単射性が分かります。逆方向では、各出力の原像がただ一つあることから逆写像を作ります。Lean では `Equiv.ofBijective` が古典的選択を使ってこの操作を行います。
"
