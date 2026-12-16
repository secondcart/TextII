import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 31
Title "商集合を列挙する"

Introduction "
同値類全体という集合と、四つの同値類を並べた集合を比べます。各候補を実際に生む代表元を示す向きも忘れないようにしましょう。
"

/-- 商集合を列挙する。 -/
Statement : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  Hint "集合の集合の外延性を一段だけ適用します。"
  Hint (hidden := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint "任意の整数集合 S を取ります。"
  Hint (hidden := true) "入力例　`intro S`"
  intro S
  Hint "右辺の列挙集合への所属を四つの等号の選言にします。"
  Hint (hidden := true) "入力例　`simp only [Set.mem_insert_iff, Set.mem_singleton_iff]`"
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  Hint "両方向に分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "{S} が同値類全体に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hS`"
  intro hS
  Hint "{S} が整数 n の同値類であると取り出します。"
  Hint (hidden := true) "入力例　`rcases {hS} with ⟨n, heq⟩`"
  rcases hS with ⟨n, heq⟩
  Hint "{S} を {n} の同値類に置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "前問の列挙の完全性を使います。"
  Hint (hidden := true) "入力例　`exact TextII.mod4Four {n}`"
  exact TextII.mod4Four n
  Hint "逆方向では {S} が四つの候補のいずれかと仮定します。"
  Hint (hidden := true) "入力例　`intro hS`"
  intro hS
  Hint "四つの等号で場合分けします。"
  Hint (hidden := true) "入力例　`rcases {hS} with h0 | h1 | h2 | h3`"
  rcases hS with h0 | h1 | h2 | h3
  Hint "最初の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "代表元0を与えます。"
  Hint (hidden := true) "入力例　`exact ⟨0, rfl⟩`"
  exact ⟨0, rfl⟩
  Hint "二番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "代表元1を与えます。"
  Hint (hidden := true) "入力例　`exact ⟨1, rfl⟩`"
  exact ⟨1, rfl⟩
  Hint "三番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "代表元2を与えます。"
  Hint (hidden := true) "入力例　`exact ⟨2, rfl⟩`"
  exact ⟨2, rfl⟩
  Hint "四番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "代表元3を与えます。"
  Hint (hidden := true) "入力例　`exact ⟨3, rfl⟩`"
  exact ⟨3, rfl⟩

NewTheorem TextII.mod4Four TextII.mod4Distinct

Conclusion "
### 紙の証明
任意の類は余りを代表元にして四候補のどれかに書けます。逆に各候補は 0, 1, 2, 3 のいずれかを代表元とするので、確かに同値類です。前問より重複もなく、ちょうど四つです。
"
