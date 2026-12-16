import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 10
Title "共通の元を持つ同値類は一致"

Introduction "
二つの類に共通の元 x があるとします。まず a と b を x 経由で結び、次に任意の y の所属を比べます。x と y の役割を分けてください。
"

/-- 共通の元を持つ同値類は一致。 -/
Statement {α : Type*} {R : α → α → Prop} (h : Equivalence R) (a b : α) (hc : ∃ x : α, x ∈ TextII.eqClass R a ∧ x ∈ TextII.eqClass R b) : TextII.eqClass R a = TextII.eqClass R b := by
  Hint (strict := true) "共通の元 x と二つの所属条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hc} with ⟨x, hxa, hxb⟩`"
  rcases hc with ⟨x, hxa, hxb⟩
  Hint (strict := true) "一つ目の所属を関係に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.mem_eqClass] at {hxa}`"
  simp only [TextII.mem_eqClass] at hxa
  Hint (strict := true) "二つ目の所属を関係に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.mem_eqClass] at {hxb}`"
  simp only [TextII.mem_eqClass] at hxb
  Hint (strict := true) "対称性で {x} から {a} への関係を逆にします。"
  Hint (hidden := true) (strict := true) "入力例　`have hax : {R} {a} {x} := {h}.symm {hxa}`"
  have hax : R a x := h.symm hxa
  Hint (strict := true) "{a} から {x}、{x} から {b} を推移性でつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {R} {a} {b} := {h}.trans {hax} {hxb}`"
  have hab : R a b := h.trans hax hxb
  Hint (strict := true) "外延性を一段適用して集合の等号を所属の同値に変えます。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の元 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "両側の所属を関係に翻訳します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.mem_eqClass]`"
  simp only [TextII.mem_eqClass]
  Hint (strict := true) "同値を二方向に分けます。最初は `{R} {y} {a} → {R} {y} {b}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{y} と {a} の関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hya`"
  intro hya
  Hint (strict := true) "{y} から {a}、{a} から {b} をつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.trans {hya} {hab}`"
  exact h.trans hya hab
  Hint (strict := true) "逆方向では {y} と {b} の関係を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hyb`"
  intro hyb
  Hint (strict := true) "{y} から {b}、{b} から {a} をつなぎます。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.trans {hyb} ({h}.symm {hab})`"
  exact h.trans hyb (h.symm hab)

Conclusion "
### 紙の証明
R x a と R x b から、対称性と推移性により R a b が従います。任意の y について R y a なら R y b です。逆も R b a を使えば同様です。よって二つの類は同じ元をもち、一致します。
"
