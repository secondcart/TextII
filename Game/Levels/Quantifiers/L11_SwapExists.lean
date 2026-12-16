import Game.Topics.Quantifiers

World "Quantifiers"
Level 11
Title "存在量化どうしの交換"

Introduction "
二つの証人が存在するとき、順番を変えて同じ証人を選ぶことができます。
"

/-- 存在量化どうしの交換。表示された命題を証明してください。 -/
Statement {α β : Type*} (P : α → β → Prop) : (∃ x : α, ∃ y : β, P x y) ↔ (∃ y : β, ∃ x : α, P x y) := by
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で同値を2方向に分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro h` で左辺を仮定します。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨x, y, hp⟩` で2つの証人を得ます。"
  rcases h with ⟨x, y, hp⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact ⟨{y}, {x}, {hp}⟩` で順番を交換します。"
  exact ⟨y, x, hp⟩
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "逆方向です。`intro h`。"
  intro h
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨y, x, hp⟩`。"
  rcases h with ⟨y, x, hp⟩
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "元の順に戻します。`exact ⟨{x}, {y}, {hp}⟩`。"
  exact ⟨x, y, hp⟩

Conclusion "
同じ種類の量化記号は、範囲が独立なら交換できます。
"
