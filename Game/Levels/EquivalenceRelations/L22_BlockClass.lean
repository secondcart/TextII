import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 22
Title "分割の復元の準備：ブロックと同値類の一致"

Introduction "a がブロック S に属するとき、a の新しい同値類は S そのものになります。"

/-- 分割の復元の準備：ブロックと同値類の一致。表示された命題を証明してください。 -/
Statement {α : Type*} {P : Set (Set α)} (hP : TextII.IsPartition P) (S : Set α) (hS : S ∈ P) (a : α) (ha : a ∈ S) : TextII.eqClass (TextII.sameBlock P) a = S := by
  Hint "集合の外延性を一段適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の元 x を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "左側の同値類の定義を展開します。"
  Hint (hidden := true) "入力例：`change TextII.sameBlock P x a ↔ x ∈ S`。変数名は画面に合わせてください。"
  change TextII.sameBlock P x a ↔ x ∈ S
  Hint "二方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "x と a が同じブロックに属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "共通のブロック T を取り出します。"
  Hint (hidden := true) "入力例：`rcases hx with ⟨T, hT, hxT, haT⟩`。変数名は画面に合わせてください。"
  rcases hx with ⟨T, hT, hxT, haT⟩
  Hint (strict := true) "a が双方に属するので T=S です。"
  Hint (hidden := true) "入力例：`have hTS : T = S := hP.2.1 T hT S hS a haT ha`。変数名は画面に合わせてください。"
  have hTS : T = S := hP.2.1 T hT S hS a haT ha
  Hint "目標を x が T に属することに変えます。"
  Hint (hidden := true) "入力例：`rw [← hTS]`。変数名は画面に合わせてください。"
  rw [← hTS]
  Hint "所属条件は既にあります。"
  Hint (hidden := true) "入力例：`exact hxT`。変数名は画面に合わせてください。"
  exact hxT
  Hint "逆向きでは x が S に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hx`。変数名は画面に合わせてください。"
  intro hx
  Hint "x と a を含むブロックとして S を選びます。"
  Hint (hidden := true) "入力例：`exact ⟨S, hS, hx, ha⟩`。変数名は画面に合わせてください。"
  exact ⟨S, hS, hx, ha⟩


NewTheorem TextII.relationRoundTrip

Conclusion "分割を復元するための補助定理です。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の外延性を一段適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の元 x を取ります。 Lean：`intro x`\n3. 定義上等しい具体的な式に読み替える。 左側の同値類の定義を展開します。 Lean：`change TextII.sameBlock P x a ↔ x ∈ S`\n4. 結論を構成する条件を個別に示す。 二方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 x と a が同じブロックに属すると仮定します。 Lean：`intro hx`\n6. 仮定を分解し、必要な証人や条件を取り出す。 共通のブロック T を取り出します。 Lean：`rcases hx with ⟨T, hT, hxT, haT⟩`\n7. 後で利用する中間結果を証明する。 a が双方に属するので T=S です。 Lean：`have hTS : T = S := hP.2.1 T hT S hS a haT ha`\n8. 等式または同値を用いて書き換える。 目標を x が T に属することに変えます。 Lean：`rw [← hTS]`\n9. 得られた証明を現在の結論に適用する。 所属条件は既にあります。 Lean：`exact hxT`\n10. 仮定を置くか、任意の対象を固定する。 逆向きでは x が S に属すると仮定します。 Lean：`intro hx`\n11. 得られた証明を現在の結論に適用する。 x と a を含むブロックとして S を選びます。 Lean：`exact ⟨S, hS, hx, ha⟩`"
