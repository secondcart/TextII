import Game.Topics.ImagesPreimages

namespace TextII
set_option autoImplicit false

theorem compInjective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (g ∘ f) := by
  intro a b hab
  have hmid : f a = f b := hg hab
  apply hf
  exact hmid

theorem compSurjective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Surjective f) (hg : Function.Surjective g) : Function.Surjective (g ∘ f) := by
  intro c
  rcases hg c with ⟨b, hb⟩
  rcases hf b with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  change g (f a) = c
  rw [ha]
  exact hb

theorem compBijective {α β γ : Type*} (f : α → β) (g : β → γ) (hf : Function.Bijective f) (hg : Function.Bijective g) : Function.Bijective (g ∘ f) := by
  constructor
  exact TextII.compInjective f g hf.1 hg.1
  exact TextII.compSurjective f g hf.2 hg.2

theorem injectiveOfComp {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Injective (g ∘ f)) : Function.Injective f := by
  intro a b hab
  have hcomp : (g ∘ f) a = (g ∘ f) b := congrArg g hab
  apply h
  exact hcomp

theorem surjectiveOfComp {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Surjective (g ∘ f)) : Function.Surjective g := by
  intro c
  rcases h c with ⟨a, ha⟩
  refine ⟨f a, ?_⟩
  exact ha

theorem compBijectiveParts {α β γ : Type*} (f : α → β) (g : β → γ) (h : Function.Bijective (g ∘ f)) : Function.Injective f ∧ Function.Surjective g := by
  constructor
  exact TextII.injectiveOfComp f g h.1
  exact TextII.surjectiveOfComp f g h.2

theorem middleCompBijective : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo) := by
  constructor
  intro a b hab
  cases a
  cases b
  rfl
  intro c
  cases c
  exact ⟨(), rfl⟩

theorem oneToTwoNotSurjective : ¬ Function.Surjective TextII.oneToTwo := by
  intro h
  rcases h true with ⟨a, ha⟩
  cases ha

theorem twoToOneNotInjective : ¬ Function.Injective TextII.twoToOne := by
  intro h
  have heq : TextII.twoToOne false = TextII.twoToOne true := rfl
  have hbad : false = true := h heq
  cases hbad

def projection {α : Type*} (s : Setoid α) : α → Quotient s := Quotient.mk s

theorem projectionSurjective {α : Type*} (s : Setoid α) : Function.Surjective (TextII.projection s) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro a
  exact ⟨a, rfl⟩

def descend {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : Quotient s → β := Quotient.lift (s := s) f h

theorem descendOnRep {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (a : α) : TextII.descend s f h (TextII.projection s a) = f a := by
  rfl

theorem factorExist {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : f = TextII.descend s f h ∘ TextII.projection s := by
  funext a
  rfl

theorem factorUniqueness {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (H : Quotient s → β) (hH : f = H ∘ TextII.projection s) : H = TextII.descend s f h := by
  funext q
  rcases TextII.projectionSurjective s q with ⟨a, ha⟩
  rw [← ha]
  have hv : f a = H (TextII.projection s a) := congrFun hH a
  exact hv.symm

theorem factorUnique {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) : ∃! F : Quotient s → β, f = F ∘ TextII.projection s := by
  refine ⟨TextII.descend s f h, ?_, ?_⟩
  exact TextII.factorExist s f h
  intro H hH
  exact TextII.factorUniqueness s f h H hH

theorem descendSurjective {α β : Type*} (s : Setoid α) (f : α → β) (h : ∀ a b : α, s.r a b → f a = f b) (hf : Function.Surjective f) : Function.Surjective (TextII.descend s f h) := by
  apply TextII.surjectiveOfComp (TextII.projection s) (TextII.descend s f h)
  exact hf

abbrev Mod (d : ℤ) := Quotient (modSetoid d)

def qmod (d n : ℤ) : Mod d := projection (modSetoid d) n

theorem mod4To2Rel (a b : ℤ) (h : TextII.modRel 4 a b) : TextII.modRel 2 a b := by
  rcases h with ⟨k, hk⟩
  unfold TextII.modRel
  refine ⟨2 * k, ?_⟩
  rw [hk]
  ring

theorem mod4To2Respect (a b : ℤ) (h : (TextII.modSetoid 4).r a b) : TextII.qmod 2 a = TextII.qmod 2 b := by
  apply Quotient.sound
  exact TextII.mod4To2Rel a b h

def mod4To2 : Mod 4 → Mod 2 := descend (modSetoid 4) (qmod 2) mod4To2Respect

theorem mod4To2Surjective : Function.Surjective TextII.mod4To2 := by
  apply TextII.descendSurjective (TextII.modSetoid 4) (TextII.qmod 2) TextII.mod4To2Respect
  exact TextII.projectionSurjective (TextII.modSetoid 2)

theorem q4ZeroEqFour : TextII.qmod 4 0 = TextII.qmod 4 4 := by
  apply Quotient.sound
  refine ⟨-1, ?_⟩
  norm_num

theorem q3ZeroNeFour : TextII.qmod 3 0 ≠ TextII.qmod 3 4 := by
  intro heq
  have hr : TextII.modRel 3 0 4 := Quotient.exact heq
  rcases hr with ⟨k, hk⟩
  omega

theorem noMod4To3 : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n := by
  intro h
  rcases h with ⟨F, hF⟩
  apply TextII.q3ZeroNeFour
  have heq := congrArg F TextII.q4ZeroEqFour
  rw [hF 0, hF 4] at heq
  exact heq

theorem projectionInjectiveIff {α : Type*} (s : Setoid α) : Function.Injective (TextII.projection s) ↔ ∀ a b : α, s.r a b → a = b := by
  constructor
  intro hi a b hab
  apply hi
  exact Quotient.sound hab
  intro h a b hab
  apply h a b
  exact Quotient.exact hab

def fiberSetoid {α β : Type*} (f : α → β) : Setoid α where
  r := fun a b => f a = f b
  iseqv := by
    constructor
    intro a
    rfl
    intro a b hab
    exact hab.symm
    intro a b c hab hbc
    exact hab.trans hbc

def toRange {α β : Type*} (f : α → β) (a : α) : Set.range f := ⟨f a, ⟨a, rfl⟩⟩

theorem toRangeRespect {α β : Type*} (f : α → β) (a b : α) (h : (TextII.fiberSetoid f).r a b) : TextII.toRange f a = TextII.toRange f b := by
  apply Subtype.ext
  exact h

def quotientToRange {α β : Type*} (f : α → β) : Quotient (fiberSetoid f) → Set.range f := descend (fiberSetoid f) (toRange f) (toRangeRespect f)

theorem quotientToRangeInjective {α β : Type*} (f : α → β) : Function.Injective (TextII.quotientToRange f) := by
  intro q r hqr
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) q with ⟨a, ha⟩
  rcases TextII.projectionSurjective (TextII.fiberSetoid f) r with ⟨b, hb⟩
  rw [← ha, ← hb] at hqr
  rw [← ha, ← hb]
  have heq : f a = f b := congrArg Subtype.val hqr
  exact Quotient.sound heq

theorem quotientToRangeSurjective {α β : Type*} (f : α → β) : Function.Surjective (TextII.quotientToRange f) := by
  intro y
  rcases y.property with ⟨a, ha⟩
  refine ⟨TextII.projection (TextII.fiberSetoid f) a, ?_⟩
  apply Subtype.ext
  exact ha

theorem quotientToRangeBijective {α β : Type*} (f : α → β) : Function.Bijective (TextII.quotientToRange f) := by
  constructor
  exact TextII.quotientToRangeInjective f
  exact TextII.quotientToRangeSurjective f

end TextII

/--
`TextII.projection s a = Quotient.mk s a`

`TextII.projection s` は元をその同値類に送る写像です。`s.r a b` の証明から `Quotient.sound` で射影の等号を得られます。逆向きには `Quotient.exact` を使います。
-/
DefinitionDoc TextII.projection as "TextII.projection"
/--
`Quotient.lift (s := s) f h : Quotient s → β`

`h : ∀ a b, s.r a b → f a = f b` は、同じ類のどの代表元を使っても出力が一致するという条件です。`Quotient.lift (s := s) f h (Quotient.mk s a) = f a` は `rfl` で確認できます。
-/
DefinitionDoc Quotient.lift as "Quotient.lift"
/--
`TextII.descend s f h = Quotient.lift (s := s) f h`

`h : ∀ a b, s.r a b → f a = f b` を渡すと、`f : α → β` から `Quotient s → β` 型の写像が得られます。類の代表元で計算するには `TextII.descendOnRep s f h a` を使います。
-/
DefinitionDoc TextII.descend as "TextII.descend"
/--
`TextII.Mod d = Quotient (TextII.modSetoid d)`

`d : ℤ` に対し、差が d の倍数になる整数を同一視した商型です。整数 n の属する類は `TextII.qmod d n` と書きます。
-/
DefinitionDoc TextII.Mod as "TextII.Mod"
/--
`TextII.qmod d n = TextII.projection (TextII.modSetoid d) n`

`TextII.qmod d a = TextII.qmod d b` の証明は `apply Quotient.sound` で `TextII.modRel d a b` に帰着します。差の順序は `a - b` です。
-/
DefinitionDoc TextII.qmod as "TextII.qmod"
/--
`TextII.mod4To2 (TextII.qmod 4 n) = TextII.qmod 2 n`

法 4 の類を、その代表元の法 2 の類に送ります。代表元を替えても値が一致することは `TextII.mod4To2Respect` が保証し、この計算式自体は `rfl` で閉じます。
-/
DefinitionDoc TextII.mod4To2 as "TextII.mod4To2"
/--
`TextII.fiberSetoid f : Setoid α`

`(TextII.fiberSetoid f).r a b ↔ f a = f b` です。入力の等号を求めず、同じ出力を与える入力を一つの類にまとめます。`Quotient.sound` には出力の等号を渡せます。
-/
DefinitionDoc TextII.fiberSetoid as "TextII.fiberSetoid"
/--
`TextII.toRange f a : Set.range f`

`(TextII.toRange f a).val = f a` です。入力 a 自身が像への所属の証人なので、`⟨f a, ⟨a, rfl⟩⟩` と構成できます。二つの値を比べるときは `Subtype.ext` を使います。
-/
DefinitionDoc TextII.toRange as "TextII.toRange"
/--
`TextII.quotientToRange f : Quotient (TextII.fiberSetoid f) → Set.range f`

`TextII.quotientToRange f (TextII.projection (TextII.fiberSetoid f) a) = TextII.toRange f a` です。類を代表元で表せば、その代表元の出力を像の元として計算できます。
-/
DefinitionDoc TextII.quotientToRange as "TextII.quotientToRange"

/--
`TextII.compInjective f g : Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)`

`TextII.compInjective f g hf hg` に二つの単射性を渡します。合成の出力の等号には、まず `hg`、次に `hf` を適用すると入力の等号が得られます。
-/
TheoremDoc TextII.compInjective as "TextII.compInjective"
/--
`TextII.compSurjective f g : Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f)`

`TextII.compSurjective f g hf hg c` は c に届く合成の入力の存在を示します。`hg c` で中間の元 b を取り、`hf b` で最初の入力を探す順序です。
-/
TheoremDoc TextII.compSurjective as "TextII.compSurjective"
/--
`TextII.compBijective f g : Function.Bijective f → Function.Bijective g → Function.Bijective (g ∘ f)`

二つの全単射を合成できます。`h := TextII.compBijective f g hf hg` と置けば、`h.1` が合成の単射性、`h.2` が合成の全射性です。
-/
TheoremDoc TextII.compBijective as "TextII.compBijective"
/--
`TextII.injectiveOfComp f g : Function.Injective (g ∘ f) → Function.Injective f`

`TextII.injectiveOfComp f g h` で入力側の単射性を得ます。`f a = f b` なら `congrArg g` によって合成の値も等しくなるからです。
-/
TheoremDoc TextII.injectiveOfComp as "TextII.injectiveOfComp"
/--
`TextII.surjectiveOfComp f g : Function.Surjective (g ∘ f) → Function.Surjective g`

`TextII.surjectiveOfComp f g h` で出力側の全射性を得ます。`g (f a) = c` が分かれば、`f a` が g で c に届く入力です。
-/
TheoremDoc TextII.surjectiveOfComp as "TextII.surjectiveOfComp"
/--
`TextII.compBijectiveParts f g : Function.Bijective (g ∘ f) → Function.Injective f ∧ Function.Surjective g`

`(TextII.compBijectiveParts f g h).1` は f の単射性、`.2` は g の全射性を与えます。中間集合に f が通らない点があっても、合成が全単射になることがあります。
-/
TheoremDoc TextII.compBijectiveParts as "TextII.compBijectiveParts"
/--
`TextII.middleCompBijective : Function.Bijective (TextII.twoToOne ∘ TextII.oneToTwo)`

合成は `Unit → Unit` の恒等写像です。`TextII.middleCompBijective.1` で単射性を、`TextII.middleCompBijective.2` で全射性を取り出せます。
-/
TheoremDoc TextII.middleCompBijective as "TextII.middleCompBijective"
/--
`TextII.oneToTwoNotSurjective : ¬ Function.Surjective TextII.oneToTwo`

`TextII.oneToTwo` の像は `{false}` なので、`true` に届きません。全射性の仮定 h に `TextII.oneToTwoNotSurjective h` を適用すると矛盾します。
-/
TheoremDoc TextII.oneToTwoNotSurjective as "TextII.oneToTwoNotSurjective"
/--
`TextII.twoToOneNotInjective : ¬ Function.Injective TextII.twoToOne`

`TextII.twoToOne` は異なる二つの真理値を同じ `()` に送ります。単射性を仮定したときは `TextII.twoToOneNotInjective h` で矛盾を得られます。
-/
TheoremDoc TextII.twoToOneNotInjective as "TextII.twoToOneNotInjective"
/--
`TextII.projectionSurjective s : Function.Surjective (TextII.projection s)`

`rcases TextII.projectionSurjective s q with ⟨a, ha⟩` とすると、`ha : TextII.projection s a = q` が得られます。`rw [← ha]` で q を代表元から作った形に戻せます。
-/
TheoremDoc TextII.projectionSurjective as "TextII.projectionSurjective"
/--
`Quotient.inductionOn (motive := P) q : (∀ a, P (Quotient.mk s a)) → P q`

`P : Quotient s → Prop` とします。`refine Quotient.inductionOn q ?_` に続けて `intro a` とすると、任意の代表元 a の類について証明できます。すべての類に対する代表元の選択関数は要りません。
-/
TheoremDoc Quotient.inductionOn as "Quotient.inductionOn"
/--
`TextII.descendOnRep s f h a : TextII.descend s f h (TextII.projection s a) = f a`

`h : ∀ a b, s.r a b → f a = f b` を使って降ろした写像の計算規則です。`rw [TextII.descendOnRep]` で、商の上の値を元の写像の値に書き換えます。
-/
TheoremDoc TextII.descendOnRep as "TextII.descendOnRep"
/--
`TextII.factorExist s f h : f = TextII.descend s f h ∘ TextII.projection s`

`h : ∀ a b, s.r a b → f a = f b` があれば、射影を経由して f を表せます。`rw [TextII.factorExist s f h]` で f を二つの写像の合成に直せます。
-/
TheoremDoc TextII.factorExist as "TextII.factorExist"
/--
`TextII.factorUniqueness s f h H : f = H ∘ TextII.projection s → H = TextII.descend s f h`

`h : ∀ a b, s.r a b → f a = f b` とします。別の候補 H が条件 hH を満たせば、`TextII.factorUniqueness s f h H hH` で二つの候補が等しいと分かります。
-/
TheoremDoc TextII.factorUniqueness as "TextII.factorUniqueness"
/--
`TextII.factorUnique s f : (∀ a b, s.r a b → f a = f b) → ∃! F : Quotient s → β, f = F ∘ TextII.projection s`

`TextII.factorUnique s f h` に代表元によらないことの証明を渡します。`rcases` で写像 F、合成の等号、他の候補が F と等しいことの三つを取り出せます。
-/
TheoremDoc TextII.factorUnique as "TextII.factorUnique"
/--
`TextII.descendSurjective s f h : Function.Surjective f → Function.Surjective (TextII.descend s f h)`

`h : ∀ a b, s.r a b → f a = f b` とします。`TextII.descendSurjective s f h hf` は元の写像の全射性 hf を商の上の写像に移します。
-/
TheoremDoc TextII.descendSurjective as "TextII.descendSurjective"
/--
`TextII.mod4To2Rel a b : TextII.modRel 4 a b → TextII.modRel 2 a b`

`TextII.mod4To2Rel a b h` で法 4 の合同を法 2 の合同に移します。差が 4 の倍数なら 2 の倍数でもあることを使います。
-/
TheoremDoc TextII.mod4To2Rel as "TextII.mod4To2Rel"
/--
`TextII.mod4To2Respect a b : (TextII.modSetoid 4).r a b → TextII.qmod 2 a = TextII.qmod 2 b`

`TextII.mod4To2Respect` は `TextII.qmod 2` を法 4 の商の上に降ろすための証明です。法 4 で同値な入力には法 2 で同じ類を返します。
-/
TheoremDoc TextII.mod4To2Respect as "TextII.mod4To2Respect"
/--
`TextII.mod4To2Surjective : Function.Surjective TextII.mod4To2`

`TextII.mod4To2Surjective q` は法 2 の類 q に写る法 4 の類の存在を与えます。q の代表元を法 4 で見た類がその一例です。
-/
TheoremDoc TextII.mod4To2Surjective as "TextII.mod4To2Surjective"
/--
`TextII.q4ZeroEqFour : TextII.qmod 4 0 = TextII.qmod 4 4`

法 4 では 0 と 4 が同じ類を表します。`congrArg F TextII.q4ZeroEqFour` で、この類に写像 F を適用した結果も等しいと分かります。
-/
TheoremDoc TextII.q4ZeroEqFour as "TextII.q4ZeroEqFour"
/--
`TextII.q3ZeroNeFour : TextII.qmod 3 0 ≠ TextII.qmod 3 4`

法 3 では 0 と 4 は別の類です。`apply TextII.q3ZeroNeFour` で、矛盾を示す目標をこの二つの類の等号に変えられます。
-/
TheoremDoc TextII.q3ZeroNeFour as "TextII.q3ZeroNeFour"
/--
`TextII.noMod4To3 : ¬ ∃ F : TextII.Mod 4 → TextII.Mod 3, ∀ n : ℤ, F (TextII.qmod 4 n) = TextII.qmod 3 n`

法 4 で同じ類を表す 0 と 4 に、指定は異なる行き先を要求します。`TextII.noMod4To3 ⟨F, hF⟩` はその指定を満たすという仮定から矛盾を導きます。定値写像などは作れます。
-/
TheoremDoc TextII.noMod4To3 as "TextII.noMod4To3"
/--
`TextII.projectionInjectiveIff s : Function.Injective (TextII.projection s) ↔ ∀ a b, s.r a b → a = b`

`(TextII.projectionInjectiveIff s).mp hi` は射影が単射なら同値な元が等しいことを示します。`.mpr` でこの条件から単射性を得ます。
-/
TheoremDoc TextII.projectionInjectiveIff as "TextII.projectionInjectiveIff"
/--
`TextII.toRangeRespect f a b : (TextII.fiberSetoid f).r a b → TextII.toRange f a = TextII.toRange f b`

`TextII.toRangeRespect f` を使うと、`TextII.toRange f` を同じ出力でまとめた商の上に降ろせます。像の元の等号は `Subtype.ext` で値の等号に帰着します。
-/
TheoremDoc TextII.toRangeRespect as "TextII.toRangeRespect"
/--
`TextII.quotientToRangeInjective f : Function.Injective (TextII.quotientToRange f)`

`TextII.quotientToRangeInjective f hqr` は出力の等号から二つの類の等号を与えます。代表元で出力が等しいことが、そのまま同値関係の条件になります。
-/
TheoremDoc TextII.quotientToRangeInjective as "TextII.quotientToRangeInjective"
/--
`TextII.quotientToRangeSurjective f : Function.Surjective (TextII.quotientToRange f)`

`TextII.quotientToRangeSurjective f y` を使うと、像の元 y に写る類が取れます。`y.property` から得た入力の類が証人です。
-/
TheoremDoc TextII.quotientToRangeSurjective as "TextII.quotientToRangeSurjective"
/--
`TextII.quotientToRangeBijective f : Function.Bijective (TextII.quotientToRange f)`

出力の等しい入力をまとめた商と像が一対一に対応します。`(TextII.quotientToRangeBijective f).1` は単射性、`.2` は全射性の証明です。
-/
TheoremDoc TextII.quotientToRangeBijective as "TextII.quotientToRangeBijective"
