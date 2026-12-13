import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 31
Title "演習11.8総仕上げ：商集合を列挙する"

Introduction "商集合の元が四つの候補で尽くされることを集合の等号として示します。前問の相異性と合わせて、ちょうど四つの元を持つことが分かります。"

/-- 演習11.8総仕上げ：商集合を列挙する。表示された命題を証明してください。 -/
Statement : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  Hint "集合の集合の外延性を一段だけ適用します。"
  apply Set.ext
  Hint "任意の整数集合 S を取ります。"
  intro S
  Hint "右辺の列挙集合への所属を四つの等号の選言にします。"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "両方向に分けます。"
  constructor
  Hint "S が同値類全体に属すると仮定します。"
  intro hS
  Hint "S が整数 n の同値類であると取り出します。"
  rcases hS with ⟨n, heq⟩
  Hint "S を n の同値類に置き換えます。"
  subst S
  Hint "前問の列挙の完全性を使います。"
  exact TextII.mod4Four n
  Hint "逆方向では S が四つの候補のいずれかと仮定します。"
  intro hS
  Hint "四つの等号で場合分けします。"
  rcases hS with h0 | h1 | h2 | h3
  Hint "最初の候補へ置き換えます。"
  subst S
  Hint "代表元0を与えます。"
  exact ⟨0, rfl⟩
  Hint "二番目の候補へ置き換えます。"
  subst S
  Hint "代表元1を与えます。"
  exact ⟨1, rfl⟩
  Hint "三番目の候補へ置き換えます。"
  subst S
  Hint "代表元2を与えます。"
  exact ⟨2, rfl⟩
  Hint "四番目の候補へ置き換えます。"
  subst S
  Hint "代表元3を与えます。"
  exact ⟨3, rfl⟩

NewTheorem TextII.mod4Four

NewTheorem TextII.mod4Distinct

Conclusion "法4の商集合の列挙が完成しました。"
