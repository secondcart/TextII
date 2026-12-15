import Game.Levels.Propositions
import Game.Levels.Connectives
import Game.Levels.Implications
import Game.Levels.Quantifiers
import Game.Levels.Inference
import Game.Levels.Sets
import Game.Levels.SetOperations
import Game.Levels.SetFamilies
import Game.Levels.PowersetsProducts
import Game.Levels.Relations
import Game.Levels.EquivalenceRelations
import Game.Levels.OrderRelations
import Game.Levels.Maps
import Game.Levels.Bijections
import Game.Levels.ImagesPreimages
import Game.Levels.CompositionQuotients
import Game.Levels.FiniteInfinite
import Game.Levels.CardinalityBijections
import Game.Levels.CountableSets
import Game.Levels.UncountableSets
import Game.Levels.CantorTheorem
import Game.Levels.NaiveSetTheory
import Game.Levels.ZFCAxioms
import Game.Levels.ChoiceAxiom
import Game.Levels.NaturalConstruction
import Game.Levels.NumberConstruction
import Game.Levels.StructureIsomorphisms
import Game.Levels.BasicExercises
import Game.Levels.AdvancedExercises

Title "Lean 4で学ぶ集合・論理・数学基礎"
Introduction "
### このゲームについて
『Lean 4で学ぶ数学の証明』（TextI）の続編です。数学科の新入生を主な対象として、大学数学の基礎となる論理、集合、写像をLean 4で学んでいきます。この版は第1〜29回（命題と真理値、否定・連言・選言、含意と同値、量化記号、恒真式と推論、集合と要素、集合演算、集合族と添字、冪集合と直積、二項関係、同値関係と商集合、順序関係、写像、単射・全射・全単射、像と逆像、合成と単射・全射、有限集合と無限集合、濃度と全単射、可算集合、非可算集合、Cantorの定理、素朴な集合論の限界、ZFCの公理を眺める、選択公理、自然数を集合から作る、整数・有理数・実数の構成、構造として数学を見る、基本演習、発展演習）を収録しています。

前作で学んだ `intro`、`exact`、`constructor`、`rcases`、`use` などの操作を復習しながら、数学の表現の意味を丁寧に考えます。前作の学習を推奨しますが、別の教科書を持っていなくても、このゲームの説明を読んで進められます。

### 証明画面の使い方
`⊢` の右がゴール、上が変数や仮定です。Typewriterでタクティクを1行ずつ実行します。複数ゴールは先頭から順番に証明します。ヒントの変数名は実際の画面に合わせてください。
Execute は実行、Retry はやり直し、Next hint は次のヒントです。最後にクリア表示を確認しましょう。
"
Conclusion "第1〜29回をクリアしました。発展演習まで学習しました。"
Info "Chatには説明とヒント、TacticsとTheoremsには利用可能な操作や定理が表示されます。前作と同様、Typewriterで一手ずつ証明を進めましょう。"
Languages "en"
CaptionShort "命題・論理・集合をLean 4で学ぶ"
CaptionLong "数学の命題と変数の意味を読み解き、証明する日本語の学習ゲームです。"

Dependency Propositions → Connectives
Dependency Connectives → Implications
Dependency Implications → Quantifiers
Dependency Quantifiers → Inference
Dependency Inference → Sets
Dependency Sets → SetOperations
Dependency SetOperations → SetFamilies
Dependency SetFamilies → PowersetsProducts
Dependency PowersetsProducts → Relations
Dependency Relations → EquivalenceRelations
Dependency EquivalenceRelations → OrderRelations
Dependency OrderRelations → Maps
Dependency Maps → Bijections
Dependency Bijections → ImagesPreimages
Dependency ImagesPreimages → CompositionQuotients
Dependency CompositionQuotients → FiniteInfinite
Dependency FiniteInfinite → CardinalityBijections
Dependency CardinalityBijections → CountableSets
Dependency CountableSets → UncountableSets
Dependency UncountableSets → CantorTheorem
Dependency CantorTheorem → NaiveSetTheory
Dependency NaiveSetTheory → ZFCAxioms
Dependency ZFCAxioms → ChoiceAxiom
Dependency ChoiceAxiom → NaturalConstruction
Dependency NaturalConstruction → NumberConstruction
Dependency NumberConstruction → StructureIsomorphisms
Dependency StructureIsomorphisms → BasicExercises
Dependency BasicExercises → AdvancedExercises

MakeGame
