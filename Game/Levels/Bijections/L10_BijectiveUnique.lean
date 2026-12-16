import Game.Topics.Bijections

World "Bijections"
Level 10
Title "全単射と入力の一意存在"

Introduction "全単射では出力ごとに入力がただ一つ存在します。第4ワールドの一意存在量化を再利用します。"

/-- 全単射と入力の一意存在。 -/
Statement {α β : Type*} (f : α → β) : Function.Bijective f ↔ ∀ y : β, ∃! x : α, f x = y := by
  Hint "同値の両方向を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "全単射性を仮定し、任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro hf y`。変数名は画面に合わせてください。"
  intro hf y
  Hint "単射性 hi と全射性 hs を取り出します。"
  Hint (hidden := true) "入力例：`rcases hf with ⟨hi, hs⟩`。変数名は画面に合わせてください。"
  rcases hf with ⟨hi, hs⟩
  Hint "全射性から出力 y を与える入力 x を得ます。"
  Hint (hidden := true) "入力例：`rcases hs y with ⟨x, hx⟩`。変数名は画面に合わせてください。"
  rcases hs y with ⟨x, hx⟩
  Hint "x とその出力の等号を与え、一意性を残します。"
  Hint (hidden := true) "入力例：`refine ⟨x, hx, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨x, hx, ?_⟩
  Hint "別の候補 z と f z = y を取ります。"
  Hint (hidden := true) "入力例：`intro z hz`。変数名は画面に合わせてください。"
  intro z hz
  Hint (strict := true) "二つの値が同じ y に等しいので、出力同士の等号を得ます。"
  Hint (hidden := true) "入力例：`have heq : f z = f x := hz.trans hx.symm`。変数名は画面に合わせてください。"
  have heq : f z = f x := hz.trans hx.symm
  Hint "単射性を使って z = x を得ます。"
  Hint (hidden := true) "入力例：`exact hi heq`。変数名は画面に合わせてください。"
  exact hi heq
  Hint "逆方向：すべての出力に入力が一意に存在すると仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "単射性と全射性を別々に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "二つの入力と出力の等号を取ります。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "出力 f a に対応する唯一の入力を得ます。"
  Hint (hidden := true) "入力例：`rcases h (f a) with ⟨x, hx, huniq⟩`。変数名は画面に合わせてください。"
  rcases h (f a) with ⟨x, hx, huniq⟩
  Hint (strict := true) "a も出力 f a を与えるので、その唯一の入力に等しいです。"
  Hint (hidden := true) "入力例：`have ha : a = x := huniq a rfl`。変数名は画面に合わせてください。"
  have ha : a = x := huniq a rfl
  Hint (strict := true) "b も同じ出力を与えるので、同じ唯一の入力に等しいです。"
  Hint (hidden := true) "入力例：`have hb : b = x := huniq b hab.symm`。変数名は画面に合わせてください。"
  have hb : b = x := huniq b hab.symm
  Hint "a と b がともに x に等しいことを使います。"
  Hint (hidden := true) "入力例：`exact ha.trans hb.symm`。変数名は画面に合わせてください。"
  exact ha.trans hb.symm
  Hint "全射性：任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "一意存在の証明を分解します。"
  Hint (hidden := true) "入力例：`rcases h y with ⟨x, hx, huniq⟩`。変数名は画面に合わせてください。"
  rcases h y with ⟨x, hx, huniq⟩
  Hint "一意性は不要で、入力とその出力の等号を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨x, hx⟩`。変数名は画面に合わせてください。"
  exact ⟨x, hx⟩


Conclusion "存在は全射性、一意性は単射性に対応しています。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 同値の両方向を証明します。 Lean：`constructor`\n2. 仮定を置くか、任意の対象を固定する。 全単射性を仮定し、任意の出力 y を取ります。 Lean：`intro hf y`\n3. 仮定を分解し、必要な証人や条件を取り出す。 単射性 hi と全射性 hs を取り出します。 Lean：`rcases hf with ⟨hi, hs⟩`\n4. 仮定を分解し、必要な証人や条件を取り出す。 全射性から出力 y を与える入力 x を得ます。 Lean：`rcases hs y with ⟨x, hx⟩`\n5. 現在のゴールに対応する証明操作を行う。 x とその出力の等号を与え、一意性を残します。 Lean：`refine ⟨x, hx, ?_⟩`\n6. 仮定を置くか、任意の対象を固定する。 別の候補 z と f z = y を取ります。 Lean：`intro z hz`\n7. 後で利用する中間結果を証明する。 二つの値が同じ y に等しいので、出力同士の等号を得ます。 Lean：`have heq : f z = f x := hz.trans hx.symm`\n8. 得られた証明を現在の結論に適用する。 単射性を使って z = x を得ます。 Lean：`exact hi heq`\n9. 仮定を置くか、任意の対象を固定する。 逆方向：すべての出力に入力が一意に存在すると仮定します。 Lean：`intro h`\n10. 結論を構成する条件を個別に示す。 単射性と全射性を別々に証明します。 Lean：`constructor`\n11. 仮定を置くか、任意の対象を固定する。 二つの入力と出力の等号を取ります。 Lean：`intro a b hab`\n12. 仮定を分解し、必要な証人や条件を取り出す。 出力 f a に対応する唯一の入力を得ます。 Lean：`rcases h (f a) with ⟨x, hx, huniq⟩`\n13. 後で利用する中間結果を証明する。 a も出力 f a を与えるので、その唯一の入力に等しいです。 Lean：`have ha : a = x := huniq a rfl`\n14. 後で利用する中間結果を証明する。 b も同じ出力を与えるので、同じ唯一の入力に等しいです。 Lean：`have hb : b = x := huniq b hab.symm`\n15. 得られた証明を現在の結論に適用する。 a と b がともに x に等しいことを使います。 Lean：`exact ha.trans hb.symm`\n16. 仮定を置くか、任意の対象を固定する。 全射性：任意の出力 y を取ります。 Lean：`intro y`\n17. 仮定を分解し、必要な証人や条件を取り出す。 一意存在の証明を分解します。 Lean：`rcases h y with ⟨x, hx, huniq⟩`\n18. 得られた証明を現在の結論に適用する。 一意性は不要で、入力とその出力の等号を与えます。 Lean：`exact ⟨x, hx⟩`"
