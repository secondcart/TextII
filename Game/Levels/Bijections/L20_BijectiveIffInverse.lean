import Game.Topics.Bijections

World "Bijections"
Level 20
Title "全単射と逆写像の存在"

Introduction "
`g (f x) = x` は入力を取り戻す条件、`f (g y) = y` は目的の出力を実現する条件です。どちらから使えるか考えてみましょう。

補助定理を組み合わせて、全単射と逆写像の対応の両方向を証明します。
"

/-- 全単射と逆写像の存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  Hint (strict := true) "同値の二方向を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "含意の前提を仮定に移し、結論を目標に残します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "単射性と全射性を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hf} with ⟨hi, hs⟩`"
  rcases hf with ⟨hi, hs⟩
  Hint (strict := true) "全射性から構成した逆向きの写像を選び、二つの合成の等号を残します。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨TextII.inverseOfSurj {f} {hs}, ?_, ?_⟩`"
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  Hint (strict := true) "左側の合成の等号を各入力 x の値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext x`"
  funext x
  Hint (strict := true) "単射性を使って証明済みの左逆の等式を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.inverseLeft {f} {hi} {hs} {x}`"
  exact TextII.inverseLeft f hi hs x
  Hint (strict := true) "右側の合成の等号を各出力 y の値の等号に帰着します。"
  Hint (hidden := true) (strict := true) "入力例　`funext y`"
  funext y
  Hint (strict := true) "全射性だけから得た右逆の等式を適用します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.inverseRight {f} {hs} {y}`"
  exact TextII.inverseRight f hs y
  Hint (strict := true) "逆方向：逆写像の存在を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "逆写像 g と二つの合成の等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨g, hl, hr⟩`"
  rcases h with ⟨g, hl, hr⟩
  Hint (strict := true) "左側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have hleft : Function.LeftInverse {g} {f} := TextII.leftFromComp {hl}`"
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  Hint (strict := true) "右側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have hright : Function.RightInverse {g} {f} := TextII.rightFromComp {hr}`"
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  Hint (strict := true) "全単射性を単射性と全射性に分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左逆写像から単射性を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.injectiveOfLeft {hleft}`"
  exact TextII.injectiveOfLeft hleft
  Hint (strict := true) "右逆写像から全射性を導きます。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.surjectiveOfRight {hright}`"
  exact TextII.surjectiveOfRight hright

NewTheorem TextII.injectiveOfLeft TextII.surjectiveOfRight TextII.leftFromComp TextII.rightFromComp

Conclusion "
### 紙の証明
全単射なら各出力にただ一つの原像があり、その原像を返す写像が両側の逆写像になります。逆に両側の逆写像があれば、左逆で入力を復元でき、右逆でどの出力にも原像を与えられます。
"
