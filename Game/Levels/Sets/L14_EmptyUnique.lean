import Game.Topics.Sets

World "Sets"
Level 14
Title "空集合の一意性"

Introduction "
E と F がともに元を持たないと仮定します。空集合の存在自体ではなく、同じ型の元からなる空集合の一意性を証明します。命題6.2を再利用します。
"

/-- 空集合の一意性。表示された命題を証明してください。 -/
Statement {α : Type*} (E F : Set α) (hE : ∀ x : α, x ∉ E) (hF : ∀ x : α, x ∉ F) : E = F := by
  Hint "結論を導く定理の前提を新たな目標とする。"
  Hint (hidden := true) "`apply (TextII.eqIffSubsetBoth E F).mpr` で等号を双方向の包含に帰着します。"
  apply (TextII.eqIffSubsetBoth E F).mpr
  Hint "結論を構成する条件を個別に示す。"
  Hint (hidden := true) "`constructor` で二つの包含を分けます。"
  constructor
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で E の元を仮定します。"
  intro x hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "E には元がありません。`exact False.elim ({hE} {x} {hx})`。"
  exact False.elim (hE x hx)
  Hint "仮定を置くか、任意の対象を固定する。"
  Hint (hidden := true) "`intro x hx` で F の元を仮定します。"
  intro x hx
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "F にも元がありません。`exact False.elim ({hF} {x} {hx})`。"
  exact False.elim (hF x hx)

NewTheorem TextII.emptySubset Set.empty_subset

Conclusion "
双方向の包含を証明したので集合が一致します。第3ワールドの .mpr と第4ワールドの空集合の量化がつながります。
"
