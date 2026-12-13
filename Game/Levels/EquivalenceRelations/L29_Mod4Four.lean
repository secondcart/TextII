import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 29
Title "演習11.8-B：同値類は四つの候補に限られる"

Introduction "整数 n とその剰余は合同であり、同値類の等号が得られます。剰余の四つの場合に分けます。"

/-- 演習11.8-B：同値類は四つの候補に限られる。表示された命題を証明してください。 -/
Statement (n : ℤ) : TextII.class4 n = TextII.class4 0 ∨ TextII.class4 n = TextII.class4 1 ∨ TextII.class4 n = TextII.class4 2 ∨ TextII.class4 n = TextII.class4 3 := by
  Hint "n と剰余の合同関係を同値類の等号へ変換します。"
  have heq : TextII.class4 n = TextII.class4 (n % 4) := (TextII.classEqIff (TextII.modRelEquiv 4) n (n % 4)).mp (TextII.mod4Remainder n)
  Hint "剰余が四通りのいずれかであることを使います。"
  have hr := TextII.mod4RemainderCases n
  Hint "剰余の値で四つの場合に分けます。"
  rcases hr with h0 | h1 | h2 | h3
  Hint "剰余0の場合、最初の選言を選びます。"
  left
  Hint "heq の剰余を0へ書き換えます。"
  rw [h0] at heq
  Hint "得られた等号が目標です。"
  exact heq
  Hint "剰余1の場合、最初の候補を除きます。"
  right
  Hint "二番目の候補を選びます。"
  left
  Hint "剰余を1へ書き換えます。"
  rw [h1] at heq
  Hint "得られた等号を使います。"
  exact heq
  Hint "剰余2の場合、最初の候補を除きます。"
  right
  Hint "二番目の候補を除きます。"
  right
  Hint "三番目の候補を選びます。"
  left
  Hint "剰余を2へ書き換えます。"
  rw [h2] at heq
  Hint "得られた等号を使います。"
  exact heq
  Hint "剰余3の場合、最初の候補を除きます。"
  right
  Hint "二番目の候補を除きます。"
  right
  Hint "四番目の候補を選びます。"
  right
  Hint "剰余を3へ書き換えます。"
  rw [h3] at heq
  Hint "得られた等号を使います。"
  exact heq

NewTheorem TextII.mod4Remainder TextII.mod4RemainderCases

Conclusion "四つの候補で全てを尽くしました。まだ相異性の証明が必要です。"
