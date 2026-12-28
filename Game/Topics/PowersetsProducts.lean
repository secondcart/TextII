import Game.Topics.SetFamilies
import Mathlib.Data.Set.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

namespace TextII

/-- 自然数 1 と 2 を元とする有限集合。 -/
def two : Finset ℕ := {1, 2}

/-- Kuratowski の構成。Lean の Prod 型とは異なる。 -/
def kuratowski {α : Type*} (a b : α) : Set (Set α) := {{a}, {a, b}}

/-- 三つの相異なる文字。 -/
inductive Letter where
  | a
  | b
  | c
  deriving DecidableEq

/-- 三つの文字を元とする有限集合。 -/
def letters : Finset Letter := {Letter.a, Letter.b, Letter.c}

/-- この問題の集合 A。 -/
def exerciseA : Finset ℕ := {1, 2, 3}

/-- この問題の集合 B。 -/
def exerciseB : Finset ℕ := {4, 5}

/-- 冪集合の要素数。 -/
theorem powersetCard {α : Type*} (A : Finset α) : A.powerset.card = 2 ^ A.card := by
  exact Finset.card_powerset A

/-- 順序対の等号と成分の等号。 -/
theorem pairEqIff {α β : Type*} (a c : α) (b d : β) : ((a, b) : α × β) = (c, d) ↔ a = c ∧ b = d := by
  constructor
  intro h
  constructor
  exact congrArg Prod.fst h
  exact congrArg Prod.snd h
  intro h
  rcases h with ⟨hac, hbd⟩
  apply Prod.ext
  exact hac
  exact hbd

end TextII

/-- `Set.powerset A = {B : Set α | B ⊆ A}` です。表示は `𝒫 A` になります。所属 `B ∈ 𝒫 A` は包含 `B ⊆ A` と定義上同じ条件です。 -/
DefinitionDoc Set.powerset as "Set.powerset"

/-- `A : Finset α` は型 α の有限集合です。`{1, 1, 2} : Finset ℕ` には相異なる元が二つあります。列挙では重複を数えず、一般の集合 `Set α` とは型が異なります。 -/
DefinitionDoc Finset as "Finset"

/-- `A.card : ℕ` は A の相異なる元の個数です。例えば `({1, 2} : Finset ℕ).card = 2` です。要素数を与える等式で `rw [hA]` と書き換えられます。 -/
DefinitionDoc Finset.card as "Finset.card"

/-- `TextII.two = ({1, 2} : Finset ℕ)` です。`unfold TextII.two at h` で仮定の有限集合を列挙に直せます。 -/
DefinitionDoc TextII.two as "TextII.two"

/-- `A.powerset : Finset (Finset α)` は A の全有限部分集合を集めた有限集合です。`S ∈ A.powerset ↔ S ⊆ A` は `Finset.mem_powerset` で書き換えます。 -/
DefinitionDoc Finset.powerset as "Finset.powerset"

/-- `TextII.kuratowski a b = {{a}, {a, b}}` です。外側の型は `Set (Set α)` で、Lean の通常の順序対 `(a, b) : α × α` とは別です。`unfold TextII.kuratowski at hS` で所属条件を展開します。 -/
DefinitionDoc TextII.kuratowski as "TextII.kuratowski"

/-- `Set.prod A B = {p : α × β | p.1 ∈ A ∧ p.2 ∈ B}` です。一般の集合の直積で、`A.prod B` と表示されます。`constructor` で二成分の所属に分けられます。 -/
DefinitionDoc Set.prod as "Set.prod"

/-- `Finset.product A B = A ×ˢ B` です。型は `Finset (α × β)` で、`(A ×ˢ B).card = A.card * B.card` は `Finset.card_product` で書き換えます。 -/
DefinitionDoc Finset.product as "Finset.product"

/-- `TextII.Letter : Type`

`TextII.Letter` は三つの異なる構成子 `TextII.Letter.a`、`TextII.Letter.b`、`TextII.Letter.c` を持ちます。等号の判定ができ、`DecidableEq TextII.Letter` が用意されています。例えば `x : TextII.Letter` に `cases x` を使うと、三つの場合に分かれます。 -/
DefinitionDoc TextII.Letter as "TextII.Letter"

/-- `TextII.letters = ({TextII.Letter.a, TextII.Letter.b, TextII.Letter.c} : Finset TextII.Letter)` です。所属条件は定義を `unfold` してから `Finset.mem_insert` などで展開できます。 -/
DefinitionDoc TextII.letters as "TextII.letters"

/-- `TextII.exerciseA = ({1, 2, 3} : Finset ℕ)` です。`unfold TextII.exerciseA` で集合の元を列挙した式になります。 -/
DefinitionDoc TextII.exerciseA as "TextII.exerciseA"

/-- `TextII.exerciseB = ({4, 5} : Finset ℕ)` です。`unfold TextII.exerciseB at h` で仮定中の集合を展開できます。 -/
DefinitionDoc TextII.exerciseB as "TextII.exerciseB"

/-- `Prod.fst (a, b) = a` です。任意の順序対 p の第一成分を返す関数で、`p.1` とも書けます。順序対の等号 h に `congrArg Prod.fst h` を使うと第一成分の等号が得られます。 -/
DefinitionDoc Prod.fst as "Prod.fst"

/-- `Prod.snd (a, b) = b` です。任意の順序対 p の第二成分を返す関数で、`p.2` とも書けます。順序対の等号 h に `congrArg Prod.snd h` を使うと第二成分の等号が得られます。 -/
DefinitionDoc Prod.snd as "Prod.snd"

/-- `Finset.insert_eq_of_mem : a ∈ A → insert a A = A` です。型 α の等号が判定できるとき、所属の証明 ha から `Finset.insert_eq_of_mem ha` で集合の等号が得られます。 -/
TheoremDoc Finset.insert_eq_of_mem as "Finset.insert_eq_of_mem"

/-- `Finset.mem_powerset : S ∈ A.powerset ↔ S ⊆ A` です。`rw [Finset.mem_powerset] at hS` は冪集合への所属の仮定を包含に書き換えます。ゴールでも同様に使えます。 -/
TheoremDoc Finset.mem_powerset as "Finset.mem_powerset"

/-- `Finset.mem_singleton : x ∈ ({a} : Finset α) ↔ x = a` です。`rw [Finset.mem_singleton] at hx` で一点集合への所属を等号に変えられます。 -/
TheoremDoc Finset.mem_singleton as "Finset.mem_singleton"

/-- `Finset.mem_insert : x ∈ insert a A ↔ x = a ∨ x ∈ A` です。等号が判定できる型の有限集合について、挿入への所属を選言に書き換えます。`rw [Finset.mem_insert] at hx` の後に `rcases hx with he | hx` で候補を分けられます。 -/
TheoremDoc Finset.mem_insert as "Finset.mem_insert"

/-- `Finset.mem_product : p ∈ A ×ˢ B ↔ p.1 ∈ A ∧ p.2 ∈ B` です。`rw [Finset.mem_product]` で有限集合の直積への所属を二成分の連言に直します。 -/
TheoremDoc Finset.mem_product as "Finset.mem_product"

/-- `Finset.card_powerset A : A.powerset.card = 2 ^ A.card` です。`rw [Finset.card_powerset]` で冪集合の要素数を 2 のべきに書き換えます。 -/
TheoremDoc Finset.card_powerset as "Finset.card_powerset"

/-- `h : a = b` に対して `congrArg f h : f a = f b` です。例えば順序対の等号 h から `congrArg Prod.fst h` で第一成分の等号を得られます。 -/
TheoremDoc congrArg as "congrArg"

/-- `TextII.pairEqIff a c b d : (a, b) = (c, d) ↔ a = c ∧ b = d` です。例えば `(TextII.pairEqIff a c b d).mp h` で順序対の等号 h から二成分の等号を取り出せます。 -/
TheoremDoc TextII.pairEqIff as "TextII.pairEqIff"

/-- `Finset.card_product A B : (A ×ˢ B).card = A.card * B.card` です。`rw [Finset.card_product]` で直積の要素数を積に書き換えます。ゴールも `A ×ˢ B` の記法で書くと直接照合できます。 -/
TheoremDoc Finset.card_product as "Finset.card_product"

/-- `Finset.card_triple_eq_three_iff : ({a, b, c} : Finset α).card = 3 ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c` です。`Finset.card_triple_eq_three_iff.mpr ⟨hab, hac, hbc⟩` で異なる三元から要素数 3 を得られます。 -/
TheoremDoc Finset.card_triple_eq_three_iff as "Finset.card_triple_eq_three_iff"

/-- `TextII.powersetCard A : A.powerset.card = 2 ^ A.card` です。第10問の公式をこの名前で再利用します。`rw [TextII.powersetCard, hA]` で既知の要素数に書き換えられます。 -/
TheoremDoc TextII.powersetCard as "TextII.powersetCard"

/-- `Subtype.ext : x.val = y.val → x = y`

同じ部分型の元 x と y の等しさは、`apply Subtype.ext` で値の等しさに帰着できます。条件の証明どうしを比較する必要はありません。 -/
TheoremDoc Subtype.ext as "Subtype.ext"

/-- `Prod.ext : p.1 = q.1 → p.2 = q.2 → p = q`

`apply Prod.ext` で順序対の等号を二つのゴールに分け、第一成分の等号、第二成分の等号の順に示します。 -/
TheoremDoc Prod.ext as "Prod.ext"
