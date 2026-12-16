import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 31
Title "演習11.8総仕上げ：商集合を列挙する"

Introduction "商集合の元が四つの候補で尽くされることを集合の等号として示します。前問の相異性と合わせて、ちょうど四つの元を持つことが分かります。"

/-- 演習11.8総仕上げ：商集合を列挙する。表示された命題を証明してください。 -/
Statement : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  Hint "集合の集合の外延性を一段だけ適用します。"
  Hint (hidden := true) "入力例：`apply Set.ext`。変数名は画面に合わせてください。"
  apply Set.ext
  Hint "任意の整数集合 S を取ります。"
  Hint (hidden := true) "入力例：`intro S`。変数名は画面に合わせてください。"
  intro S
  Hint "右辺の列挙集合への所属を四つの等号の選言にします。"
  Hint (hidden := true) "入力例：`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`。変数名は画面に合わせてください。"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "両方向に分けます。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "S が同値類全体に属すると仮定します。"
  Hint (hidden := true) "入力例：`intro hS`。変数名は画面に合わせてください。"
  intro hS
  Hint "S が整数 n の同値類であると取り出します。"
  Hint (hidden := true) "入力例：`rcases hS with ⟨n, heq⟩`。変数名は画面に合わせてください。"
  rcases hS with ⟨n, heq⟩
  Hint "S を n の同値類に置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "前問の列挙の完全性を使います。"
  Hint (hidden := true) "入力例：`exact TextII.mod4Four n`。変数名は画面に合わせてください。"
  exact TextII.mod4Four n
  Hint "逆方向では S が四つの候補のいずれかと仮定します。"
  Hint (hidden := true) "入力例：`intro hS`。変数名は画面に合わせてください。"
  intro hS
  Hint "四つの等号で場合分けします。"
  Hint (hidden := true) "入力例：`rcases hS with h0 | h1 | h2 | h3`。変数名は画面に合わせてください。"
  rcases hS with h0 | h1 | h2 | h3
  Hint "最初の候補へ置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "代表元0を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨0, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨0, rfl⟩
  Hint "二番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "代表元1を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨1, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨1, rfl⟩
  Hint "三番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "代表元2を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨2, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨2, rfl⟩
  Hint "四番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例：`subst S`。変数名は画面に合わせてください。"
  subst S
  Hint "代表元3を与えます。"
  Hint (hidden := true) "入力例：`exact ⟨3, rfl⟩`。変数名は画面に合わせてください。"
  exact ⟨3, rfl⟩

NewTheorem TextII.mod4Four

NewTheorem TextII.mod4Distinct

Conclusion "法4の商集合の列挙が完成しました。\n\n### 証明の流れとLeanの対応\n1. 結論を導く定理の前提を新たな目標とする。 集合の集合の外延性を一段だけ適用します。 Lean：`apply Set.ext`\n2. 仮定を置くか、任意の対象を固定する。 任意の整数集合 S を取ります。 Lean：`intro S`\n3. 指定された規則で式を簡約する。 右辺の列挙集合への所属を四つの等号の選言にします。 Lean：`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`\n4. 結論を構成する条件を個別に示す。 両方向に分けます。 Lean：`constructor`\n5. 仮定を置くか、任意の対象を固定する。 S が同値類全体に属すると仮定します。 Lean：`intro hS`\n6. 仮定を分解し、必要な証人や条件を取り出す。 S が整数 n の同値類であると取り出します。 Lean：`rcases hS with ⟨n, heq⟩`\n7. 等しい対象を置き換える。 S を n の同値類に置き換えます。 Lean：`subst S`\n8. 得られた証明を現在の結論に適用する。 前問の列挙の完全性を使います。 Lean：`exact TextII.mod4Four n`\n9. 仮定を置くか、任意の対象を固定する。 逆方向では S が四つの候補のいずれかと仮定します。 Lean：`intro hS`\n10. 仮定を分解し、必要な証人や条件を取り出す。 四つの等号で場合分けします。 Lean：`rcases hS with h0 | h1 | h2 | h3`\n11. 等しい対象を置き換える。 最初の候補へ置き換えます。 Lean：`subst S`\n12. 得られた証明を現在の結論に適用する。 代表元0を与えます。 Lean：`exact ⟨0, rfl⟩`\n13. 等しい対象を置き換える。 二番目の候補へ置き換えます。 Lean：`subst S`\n14. 得られた証明を現在の結論に適用する。 代表元1を与えます。 Lean：`exact ⟨1, rfl⟩`\n15. 等しい対象を置き換える。 三番目の候補へ置き換えます。 Lean：`subst S`\n16. 得られた証明を現在の結論に適用する。 代表元2を与えます。 Lean：`exact ⟨2, rfl⟩`\n17. 等しい対象を置き換える。 四番目の候補へ置き換えます。 Lean：`subst S`\n18. 得られた証明を現在の結論に適用する。 代表元3を与えます。 Lean：`exact ⟨3, rfl⟩`"
