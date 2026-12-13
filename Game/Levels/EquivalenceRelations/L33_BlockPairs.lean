import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 33
Title "演習11.9：分割が定める関係を列挙する"

Introduction "二つのブロックから各4個の順序対が得られます。前問の定理で所属を展開し、第9ワールドの順序対の等号の定理を使います。"

/-- 演習11.9：分割が定める関係を列挙する。表示された命題を証明してください。 -/
Statement : {p : ℕ × ℕ | TextII.sameBlock TextII.blocks p.1 p.2} = ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ)) := by
  Hint "関係を表す集合の等号に外延性を適用します。"
  apply Set.ext
  Hint "任意の順序対 p を取ります。"
  intro p
  Hint "順序対を二つの成分に分けます。"
  rcases p with ⟨a, b⟩
  Hint "左辺の集合の所属を関係に翻訳します。右辺は問題の列挙集合です。"
  change TextII.sameBlock TextII.blocks a b ↔ (a, b) ∈ ({(1,1), (1,3), (3,1), (3,3), (2,2), (2,4), (4,2), (4,4)} : Set (ℕ × ℕ))
  Hint "同じブロックに属する条件を前問の定理で展開します。"
  rw [TextII.blockRelIff]
  Hint "各所属を選言、順序対の等号を成分の等号の連言へ変換します。"
  simp only [TextII.oddBlock, TextII.evenBlock, Set.mem_insert_iff, Set.mem_singleton_iff, TextII.pairEqIff]
  Hint "残った自然数の等号と論理式の組み合わせを確認します。"
  omega

NewTheorem TextII.blockRelIff

NewTheorem TextII.blockPairs

Conclusion "全8個の順序対が関係を満たすことと、それ以外がないことを一つの等号で示しました。"
