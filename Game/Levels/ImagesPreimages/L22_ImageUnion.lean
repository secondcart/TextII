import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 22
Title "像と和集合"

Introduction "像の場合は存在量化と選言を組み替えます。逆像の場合と違い、定義を展開するだけでは終わりません。"

/-- 像と和集合。 -/
Statement {α β : Type*} (f : α → β) (S T : Set α) : f '' (S ∪ T) = f '' S ∪ f '' T := by
  Hint "集合の等号を所属条件の同値に帰着します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の出力 y を取ります。"
  Hint (hidden := true) "入力例：`intro y`。変数名は画面に合わせてください。"
  intro y
  Hint "像と和集合への所属条件を展開します。"
  Hint (hidden := true) "入力例：`change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)`。変数名は画面に合わせてください。"
  change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)
  Hint "同値の二方向を分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "左から右：和集合の像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "入力 x と所属・出力の等号を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨x, hx, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨x, hx, heq⟩
  Hint "x が S に属する場合と T に属する場合に分けます。"
  Hint (hidden := true) "入力例：`rcases hx with hs | ht`。変数名は画面に合わせてください。"
  rcases hx with hs | ht
  Hint "S の像への所属を示します。"
  Hint (hidden := true) "入力例：`left`。変数名は画面に合わせてください。"
  left
  Hint "同じ入力を証人に使います。"
  Hint (hidden := true) "入力例：`exact ⟨x, hs, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨x, hs, heq⟩
  Hint "T の像への所属を示します。"
  Hint (hidden := true) "入力例：`right`。変数名は画面に合わせてください。"
  right
  Hint "同じ入力を証人に使います。"
  Hint (hidden := true) "入力例：`exact ⟨x, ht, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨x, ht, heq⟩
  Hint "逆方向：S の像か T の像への所属を仮定します。"
  Hint (hidden := true) "入力例：`intro h`。変数名は画面に合わせてください。"
  intro h
  Hint "どちらの像に属するかで場合分けし、入力を取り出します。"
  Hint (hidden := true) "入力例：`rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩`。変数名は画面に合わせてください。"
  rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩
  Hint "s は S に属するので和集合にも属します。"
  Hint (hidden := true) "入力例：`exact ⟨s, Or.inl hs, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨s, Or.inl hs, heq⟩
  Hint "t は T に属するので和集合にも属します。"
  Hint (hidden := true) "入力例：`exact ⟨t, Or.inr ht, heq⟩`。変数名は画面に合わせてください。"
  exact ⟨t, Or.inr ht, heq⟩


Conclusion "任意の写像で和集合の像は像の和集合と一致します。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の等号を所属条件の同値に帰着します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の出力 y を取ります。 Lean：`intro y`\n3. 定義上等しい具体的な式に読み替える。 像と和集合への所属条件を展開します。 Lean：`change (∃ x, (x ∈ S ∨ x ∈ T) ∧ f x = y) ↔ (∃ s ∈ S, f s = y) ∨ (∃ t ∈ T, f t = y)`\n4. 結論を構成する条件を個別に示す。 同値の二方向を分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 左から右：和集合の像への所属を仮定します。 Lean：`intro h`\n6. 仮定を分解し、必要な証人や条件を取り出す。 入力 x と所属・出力の等号を取り出します。 Lean：`rcases h with ⟨x, hx, heq⟩`\n7. 仮定を分解し、必要な証人や条件を取り出す。 x が S に属する場合と T に属する場合に分けます。 Lean：`rcases hx with hs | ht`\n8. 選言の左側を示す。 S の像への所属を示します。 Lean：`left`\n9. 得られた証明を現在の結論に適用する。 同じ入力を証人に使います。 Lean：`exact ⟨x, hs, heq⟩`\n10. 選言の右側を示す。 T の像への所属を示します。 Lean：`right`\n11. 得られた証明を現在の結論に適用する。 同じ入力を証人に使います。 Lean：`exact ⟨x, ht, heq⟩`\n12. 仮定を置くか、任意の対象を固定する。 逆方向：S の像か T の像への所属を仮定します。 Lean：`intro h`\n13. 仮定を分解し、必要な証人や条件を取り出す。 どちらの像に属するかで場合分けし、入力を取り出します。 Lean：`rcases h with ⟨s, hs, heq⟩ | ⟨t, ht, heq⟩`\n14. 得られた証明を現在の結論に適用する。 s は S に属するので和集合にも属します。 Lean：`exact ⟨s, Or.inl hs, heq⟩`\n15. 得られた証明を現在の結論に適用する。 t は T に属するので和集合にも属します。 Lean：`exact ⟨t, Or.inr ht, heq⟩`"
