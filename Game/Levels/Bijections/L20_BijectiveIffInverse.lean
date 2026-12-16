import Game.Topics.Bijections

World "Bijections"
Level 20
Title "定理14.3：全単射と逆写像の存在"

Introduction "補助定理を組み合わせて、教科書の定理14.3の両方向を証明します。"

/-- 定理14.3：全単射と逆写像の存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∃ g : β → α, g ∘ f = id ∧ f ∘ g = id := by
  Hint "同値の二方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "全単射性を仮定します。"
  Hint (hidden := true) "入力例：`intro hf`。変数名は画面に合わせてください。"
  intro hf
  Hint "単射性と全射性を取り出します。"
  Hint (hidden := true) "入力例：`rcases hf with ⟨hi, hs⟩`。変数名は画面に合わせてください。"
  rcases hf with ⟨hi, hs⟩
  Hint "全射性から構成した逆向きの写像を選び、二つの合成の等号を残します。"
  Hint (hidden := true) "入力例：`refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩
  Hint "左側の合成の等号を各入力 x の値の等号に帰着します。"
  Hint (hidden := true) "入力例：`funext x`。変数名は画面に合わせてください。"
  funext x
  Hint "単射性を使って証明済みの左逆の等式を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.inverseLeft f hi hs x`。変数名は画面に合わせてください。"
  exact TextII.inverseLeft f hi hs x
  Hint "右側の合成の等号を各出力 y の値の等号に帰着します。"
  Hint (hidden := true) "入力例：`funext y`。変数名は画面に合わせてください。"
  funext y
  Hint "全射性だけから得た右逆の等式を適用します。"
  Hint (hidden := true) "入力例：`exact TextII.inverseRight f hs y`。変数名は画面に合わせてください。"
  exact TextII.inverseRight f hs y
  Hint "逆方向：逆写像の存在を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "逆写像 g と二つの合成の等式を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨g, hl, hr⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨g, hl, hr⟩
  Hint (strict := true) "左側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) "入力例：`have hleft : Function.LeftInverse g f := TextII.leftFromComp hl`。変数名は画面に合わせてください。"
  have hleft : Function.LeftInverse g f := TextII.leftFromComp hl
  Hint (strict := true) "右側の合成の等号を点ごとの条件に変換します。"
  Hint (hidden := true) "入力例：`have hright : Function.RightInverse g f := TextII.rightFromComp hr`。変数名は画面に合わせてください。"
  have hright : Function.RightInverse g f := TextII.rightFromComp hr
  Hint "全単射性を単射性と全射性に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左逆写像から単射性を導きます。"
  Hint (hidden := true) "入力例：`exact TextII.injectiveOfLeft hleft`。変数名は画面に合わせてください。"
  exact TextII.injectiveOfLeft hleft
  Hint "右逆写像から全射性を導きます。"
  Hint (hidden := true) "入力例：`exact TextII.surjectiveOfRight hright`。変数名は画面に合わせてください。"
  exact TextII.surjectiveOfRight hright

NewTheorem TextII.injectiveOfLeft TextII.surjectiveOfRight TextII.leftFromComp TextII.rightFromComp

Conclusion "全単射であることと、両側の逆写像が存在することが同値になりました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の二方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 全単射性を仮定します。 Lean：`intro hf`\n3. 仮定を分解し、必要な証人や条件を取り出す。 単射性と全射性を取り出します。 Lean：`rcases hf with ⟨hi, hs⟩`\n4. 現在のゴールに対応する証明操作を行う。 全射性から構成した逆向きの写像を選び、二つの合成の等号を残します。 Lean：`refine ⟨TextII.inverseOfSurj f hs, ?_, ?_⟩`\n5. 任意の入力での値の一致を示す。 左側の合成の等号を各入力 x の値の等号に帰着します。 Lean：`funext x`\n6. 得られた証明を現在の結論に適用する。 単射性を使って証明済みの左逆の等式を適用します。 Lean：`exact TextII.inverseLeft f hi hs x`\n7. 任意の入力での値の一致を示す。 右側の合成の等号を各出力 y の値の等号に帰着します。 Lean：`funext y`\n8. 得られた証明を現在の結論に適用する。 全射性だけから得た右逆の等式を適用します。 Lean：`exact TextII.inverseRight f hs y`\n9. 仮定を置くか、任意の対象を固定する。 逆方向：逆写像の存在を仮定します。 Lean：`intro h`\n10. 仮定を分解し、必要な証人や条件を取り出す。 逆写像 g と二つの合成の等式を取り出します。 Lean：`rcases h with ⟨g, hl, hr⟩`\n11. 後で利用する中間結果を証明する。 左側の合成の等号を点ごとの条件に変換します。 Lean：`have hleft : Function.LeftInverse g f := TextII.leftFromComp hl`\n12. 後で利用する中間結果を証明する。 右側の合成の等号を点ごとの条件に変換します。 Lean：`have hright : Function.RightInverse g f := TextII.rightFromComp hr`\n13. 結論を構成する条件を個別に示す。 全単射性を単射性と全射性に分けます。 Lean：`constructor`\n14. 得られた証明を現在の結論に適用する。 左逆写像から単射性を導きます。 Lean：`exact TextII.injectiveOfLeft hleft`\n15. 得られた証明を現在の結論に適用する。 右逆写像から全射性を導きます。 Lean：`exact TextII.surjectiveOfRight hright`"
