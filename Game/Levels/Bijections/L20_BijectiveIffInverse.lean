import Game.Topics.Bijections

World "Bijections"
Level 20
Title "定理14.3：全単射と逆写像の存在"

Introduction "補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。"

/-- 定理14.3：全単射と逆写像の存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  Hint "同値の二方向を証明します。"
  constructor
  Hint "全単射性を仮定します。"
  intro hf
  Hint "単射性と全射性を取り出します。"
  rcases hf with ⟨hi, hs⟩
  Hint "全射性から構成した逆向きの写像を選び、二つの合成の等号を残します。"
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  Hint "左側の合成の等号を各入力 x の値の等号に帰着します。"
  funext x
  Hint "単射性を使って証明済みの左逆の等式を適用します。"
  exact TextII.inverseLeft f hi hs x
  Hint "右側の合成の等号を各出力 y の値の等号に帰着します。"
  funext y
  Hint "全射性だけから得た右逆の等式を適用します。"
  exact TextII.inverseRight f hs y
  Hint "逆方向：逆写像の存在を仮定します。"
  intro h
  Hint "逆写像 g と二つの合成の等式を取り出します。"
  rcases h with ⟨g, hl, hr⟩
  Hint "左側の合成の等号を点ごとの条件に変換します。"
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  Hint "右側の合成の等号を点ごとの条件に変換します。"
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  Hint "全単射性を単射性と全射性に分けます。"
  constructor
  Hint "左逆写像から単射性を導きます。"
  exact TextII.injectiveOfLeft hleft
  Hint "右逆写像から全射性を導きます。"
  exact TextII.surjectiveOfRight hright

NewTheorem TextII.injectiveOfLeft TextII.surjectiveOfRight TextII.leftFromComp TextII.rightFromComp

Conclusion "全単射であることと、両側の逆写像が存在することが同値になりました。"
