import Game.Topics.Bijections

World "Bijections"
Level 20
Title "全単射と逆写像の存在"

Introduction "
第14・15問で作った一つの写像が、二つの合成の条件を同時に満たすことを確かめましょう。逆に、そのような写像が与えられたら、第16〜19問のどの結果から単射性と全射性が戻りますか。
"

/-- 全単射と逆写像の存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "まず {f} の全単射性を仮定し、逆写像を作る方向から始めます。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "単射性と全射性を取り出します。"
  Hint (hidden := true) "入力例　`rcases {hf} with ⟨hi, hs⟩`"
  rcases hf with ⟨hi, hs⟩
  Hint "第14・15問で左右両方の条件を確かめたのはどの写像ですか。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.inverseOfSurj {f} {hs}, ?_, ?_⟩`"
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  Hint "左側の合成の等号を各入力 x の値の等号に帰着します。"
  Hint (hidden := true) "入力例　`funext x`"
  funext x
  Hint "単射性を使って証明済みの左逆の等式を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.inverseLeft {f} {hi} {hs} {x}`"
  exact TextII.inverseLeft f hi hs x
  Hint "右側の合成の等号を各出力 y の値の等号に帰着します。"
  Hint (hidden := true) "入力例　`funext y`"
  funext y
  Hint "全射性だけから得た右逆の等式を適用します。"
  Hint (hidden := true) "入力例　`exact TextII.inverseRight {f} {hs} {y}`"
  exact TextII.inverseRight f hs y
  Hint "逆方向：逆写像の存在を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "逆写像 g と二つの合成の等式を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨g, hl, hr⟩`"
  rcases h with ⟨g, hl, hr⟩
  Hint (strict := true) "左側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have hleft : Function.LeftInverse {g} {f} := TextII.leftFromComp {hl}`"
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  Hint (strict := true) "右側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have hright : Function.RightInverse {g} {f} := TextII.rightFromComp {hr}`"
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  Hint "全単射性を単射性と全射性に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左逆写像から単射性を導きます。"
  Hint (hidden := true) "入力例　`exact TextII.injectiveOfLeft {hleft}`"
  exact TextII.injectiveOfLeft hleft
  Hint "右逆写像から全射性を導きます。"
  Hint (hidden := true) "入力例　`exact TextII.surjectiveOfRight {hright}`"
  exact TextII.surjectiveOfRight hright

NewTheorem TextII.injectiveOfLeft TextII.surjectiveOfRight TextII.leftFromComp TextII.rightFromComp

Conclusion "
### 紙の証明
全単射なら、第14問で選択公理を使って作った右逆写像が、第15問により左逆写像にもなります。各点での等式から写像の外延性で合成の等式が得られます。逆に、両側の逆写像が与えられれば、左逆の条件から単射性、右逆の条件から全射性が従います。この向きでは新たに入力を選ぶ必要はありません。
"
