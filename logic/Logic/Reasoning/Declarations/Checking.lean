import Logic.Reasoning.Declarations.Expansion

/-! Ordered checking of R and specification declarations.

There are no recursive declaration rules at this stage.  A body is expanded
against tables of successfully checked earlier declarations.  A missing table
entry is rejected, whether the name is absent or occurs later in the program.
Thus every admitted call is to an earlier declaration and every unadmitted
cycle is rejected. -/

namespace Logic.Reasoning

variable {S : Type} {signature : Signature S}
variable {definitions : DefinitionSignature S signature}

/-- The three result levels at which an attempted resource operand may be
presented.  The specification-side constructors below never accept this sum;
it is the boundary used by a future surface elaborator. -/
inductive TypedValue (definitions : DefinitionSignature S signature)
    (V : List S) where
  | data {sort : S} : DataExpr definitions V sort -> TypedValue definitions V
  | proposition : PropositionExpr definitions V -> TypedValue definitions V
  | resource : ResourceExpr definitions V -> TypedValue definitions V

/-- The level check used before an operand is put into a resource formula. -/
def asResource {V : List S} : TypedValue definitions V ->
    Option (ResourceExpr definitions V)
  | .data _ => none
  | .proposition _ => none
  | .resource formula => some formula

theorem proposition_is_not_resource {V : List S}
    (formula : PropositionExpr definitions V) :
    asResource (.proposition formula) = none := rfl

/-- One proposed declaration.  The result level is fixed by the constructor. -/
inductive Declaration (definitions : DefinitionSignature S signature) where
  | data (name : Fin definitions.dataCount)
      (body : DataExpr definitions (definitions.dataArguments name)
        (definitions.dataResult name)) : Declaration definitions
  | proposition (name : Fin definitions.propositionCount)
      (body : PropositionExpr definitions
        (definitions.propositionArguments name)) : Declaration definitions
  | resource (name : Fin definitions.resourceCount)
      (body : ResourceExpr definitions
        (definitions.resourceArguments name)) : Declaration definitions

def declarationDeclaresData (wanted : Fin definitions.dataCount) :
    Declaration definitions -> Bool
  | .data name _ => name == wanted
  | .proposition _ _ => false
  | .resource _ _ => false

def declarationDeclaresProposition
    (wanted : Fin definitions.propositionCount) :
    Declaration definitions -> Bool
  | .data _ _ => false
  | .proposition name _ => name == wanted
  | .resource _ _ => false

def declarationDeclaresResource (wanted : Fin definitions.resourceCount) :
    Declaration definitions -> Bool
  | .data _ _ => false
  | .proposition _ _ => false
  | .resource name _ => name == wanted

/-- Why an ordered program was rejected.  An unavailable declaration occurs
later or in the same recursion block; `dangling` occurs nowhere in the input. -/
inductive DeclarationError (definitions : DefinitionSignature S signature) where
  | blockData (name : Fin definitions.dataCount) (inProgram : Bool)
  | blockProposition (name : Fin definitions.propositionCount)
      (inProgram : Bool)
  | blockResource (name : Fin definitions.resourceCount) (inProgram : Bool)
  | duplicateData (name : Fin definitions.dataCount)
  | duplicateProposition (name : Fin definitions.propositionCount)
  | duplicateResource (name : Fin definitions.resourceCount)

/-- Executable observation used by tests and future error reporting. -/
def blocksData {Result : Type} (name : Fin definitions.dataCount)
    (inProgram : Bool) : Except (DeclarationError definitions) Result -> Bool
  | .error (.blockData found present) => found == name && present == inProgram
  | _ => false

/-- Tables resulting from a successful ordered check. -/
structure CompiledProgram (definitions : DefinitionSignature S signature) where
  dataTable : DataTable (signature := signature) definitions
  propositionTable : PropositionTable definitions
  resourceTable : ResourceTable definitions

namespace DataTable

variable {signature : Signature S} {definitions : DefinitionSignature S signature}

def set (table : DataTable (signature := signature) definitions)
    (name : Fin definitions.dataCount)
    (body : Term signature (definitions.dataArguments name)
      (definitions.dataResult name)) : DataTable (signature := signature) definitions :=
  fun other => if equal : other = name then
    some (cast (congrArg (fun index =>
      Term signature (definitions.dataArguments index)
        (definitions.dataResult index)) equal.symm) body)
  else table other

end DataTable

namespace PropositionTable

def set (table : PropositionTable definitions)
    (name : Fin definitions.propositionCount)
    (body : Form signature (definitions.propositionArguments name)) :
    PropositionTable definitions :=
  fun other => if equal : other = name then
    some (cast (congrArg (fun index =>
      Form signature (definitions.propositionArguments index)) equal.symm) body)
  else table other

end PropositionTable

namespace ResourceTable

def set (table : ResourceTable definitions)
    (name : Fin definitions.resourceCount)
    (body : ResourceForm definitions
      (definitions.resourceArguments name)) : ResourceTable definitions :=
  fun other => if equal : other = name then
    some (cast (congrArg (fun index =>
      ResourceForm definitions (definitions.resourceArguments index))
      equal.symm) body)
  else table other

end ResourceTable

def emptyDataTable (definitions : DefinitionSignature S signature) :
    DataTable (signature := signature) definitions := fun _ => none

def emptyPropositionTable (definitions : DefinitionSignature S signature) :
    PropositionTable definitions := fun _ => none

def emptyResourceTable (definitions : DefinitionSignature S signature) :
    ResourceTable definitions := fun _ => none

def checkDeclarations (program : List (Declaration definitions))
    (tables : CompiledProgram (signature := signature) definitions) :
    Except (DeclarationError definitions)
      (CompiledProgram (signature := signature) definitions) :=
  match program with
  | [] => .ok tables
  | entry :: rest =>
      match entry with
          | .data name body =>
              match tables.dataTable name with
              | some _ => .error (.duplicateData name)
              | none =>
                  match body.expand tables.dataTable with
                  | .error (.data missing) =>
                      .error (.blockData missing
                        (program.any (declarationDeclaresData missing)))
                  | .error (.proposition missing) =>
                      .error (.blockProposition missing false)
                  | .error (.resource missing) =>
                      .error (.blockResource missing false)
                  | .ok checkedBody =>
                      checkDeclarations rest {
                        tables with
                        dataTable := tables.dataTable.set name checkedBody }
          | .proposition name body =>
              match tables.propositionTable name with
              | some _ => .error (.duplicateProposition name)
              | none =>
                  match body.expand tables.dataTable tables.propositionTable with
                  | .error (.data missing) =>
                      .error (.blockData missing
                        (program.any (declarationDeclaresData missing)))
                  | .error (.proposition missing) =>
                      .error (.blockProposition missing
                        (program.any (declarationDeclaresProposition missing)))
                  | .error (.resource missing) =>
                      .error (.blockResource missing false)
                  | .ok checkedBody =>
                      checkDeclarations rest {
                        tables with
                        propositionTable :=
                          tables.propositionTable.set name checkedBody }
          | .resource name body =>
              match tables.resourceTable name with
              | some _ => .error (.duplicateResource name)
              | none =>
                  match body.expand tables.dataTable tables.resourceTable with
                  | .error (.data missing) =>
                      .error (.blockData missing
                        (program.any (declarationDeclaresData missing)))
                  | .error (.proposition missing) =>
                      .error (.blockProposition missing false)
                  | .error (.resource missing) =>
                      .error (.blockResource missing
                        (program.any (declarationDeclaresResource missing)))
                  | .ok checkedBody =>
                      checkDeclarations rest {
                        tables with
                        resourceTable :=
                          tables.resourceTable.set name checkedBody }

/-- Check a program in its displayed order.  No recursion is admitted. -/
def check (program : List (Declaration definitions)) :
    Except (DeclarationError definitions)
      (CompiledProgram (signature := signature) definitions) :=
  checkDeclarations program {
    dataTable := emptyDataTable definitions
    propositionTable := emptyPropositionTable definitions
    resourceTable := emptyResourceTable definitions }

end Logic.Reasoning
