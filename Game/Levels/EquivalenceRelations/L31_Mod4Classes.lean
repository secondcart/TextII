import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 31
Title "商集合を列挙する"

Introduction "
同値類全体という集合と、四つの同値類を並べた集合を比べます。各候補を実際に生む代表元を示す向きも忘れないようにしましょう。
"

/-- 商集合を列挙する。 -/
Statement : TextII.classes (TextII.modRel 4) = ({TextII.class4 0, TextII.class4 1, TextII.class4 2, TextII.class4 3} : Set (Set ℤ)) := by
  Hint "集合族を外延性で比べるために、整数の集合 S を任意に取ります。"
  Hint (hidden := true) "入力例　`ext S`"
  ext S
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
  Hint "第29問で得た、どの代表元の類も四候補のどれかに一致するという結果を使いましょう。"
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
  Hint "最初の類を定義するときに使った代表元は何ですか。"
  Hint (hidden := true) "入力例　`exact ⟨0, rfl⟩`"
  exact ⟨0, rfl⟩
  Hint "二番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "二番目の類を定める代表元を選びましょう。"
  Hint (hidden := true) "入力例　`exact ⟨1, rfl⟩`"
  exact ⟨1, rfl⟩
  Hint "三番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "三番目の類を作るには、どの整数を使いますか。"
  Hint (hidden := true) "入力例　`exact ⟨2, rfl⟩`"
  exact ⟨2, rfl⟩
  Hint "四番目の候補へ置き換えます。"
  Hint (hidden := true) "入力例　`subst {S}`"
  subst S
  Hint "最後の類に対応する代表元を与えましょう。"
  Hint (hidden := true) "入力例　`exact ⟨3, rfl⟩`"
  exact ⟨3, rfl⟩

NewTheorem TextII.mod4Four TextII.mod4Distinct

Conclusion "
### 紙の証明
任意の類は余りを代表元にして四候補のどれかに書けます。逆に各候補は 0, 1, 2, 3 のいずれかを代表元とするので、確かに同値類です。第30問の `TextII.mod4Distinct` により、この範囲で異なる余りは異なる類を表すので、ちょうど四つです。
"
