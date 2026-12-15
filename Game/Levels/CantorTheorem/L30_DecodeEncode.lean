import Game.Topics.CantorTheorem

open Set

universe cantorU

World "CantorTheorem"
Level 30
Title "単射で符号化した集合を復元できる"

Introduction "単射なら符号 i S から元の集合 S が復元できます。Classical.choose は原像の存在証明から証人を選びます。"

/-- 単射で符号化した集合を復元できる。 -/
Statement {α : Type*} (i : Set α → α) (hi : Function.Injective i) (S : Set α) : TextII.cantorDecode i (i S) = S := by
  Hint "古典的な条件分岐を扱います。"
  classical
  Hint "i S の原像として S 自身を選べます。"
  have hex : ∃ T : Set α, i T = i S := ⟨S, rfl⟩
  Hint "復号写像の定義を展開します。"
  unfold TextII.cantorDecode
  Hint "原像が存在する側の分岐を使います。"
  rw [dif_pos hex]
  Hint "単射性を使って、集合の等号を符号の等号に帰着させます。"
  apply hi
  Hint "選択された原像は条件を満たします。"
  exact Classical.choose_spec hex


Conclusion "単射で符号化した集合を復元できるを確認しました。"
